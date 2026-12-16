"""Stand-alone ELF tester of both policy call sites in each assembly source, plus the v2 size function."""
from pathlib import Path
import ast,json,re
pp=Path('entry/prover')
m=json.loads(Path('policy.json').read_text())
w=ast.literal_eval(Path('source/lean/Lvm6Params17BS.lean').read_text().split('def mchgBytesList')[1].split(':=')[1].split('/--')[0].strip())
names=[]
for v in ['v2','v4','v4p']:
 s=(pp/('prover-'+v+'.s')).read_text()
 test=s[s.index('\t.section .rodata.rf50_'):]
 hooks=re.findall(r'(?ms)^# Strict 50 KiB policy[^\n]*\n(.*?)^\tcallq\t_R\w+28draw_positions_recall_mchg_t_lvm_\w+$',s)
 assert len(hooks)==2
 for i,hook in enumerate(hooks):
    name=f'bound_{v}_{i}'
    names.append(name)
    test+=f"""
.text
.globl {name}
{name}:
    pushq %rbp
    movq %rdi,%rbp
    subq $48,%rsp
    movq %rsi,%rcx
    movq $16,0(%rsp)
    movq $65536,8(%rsp)
{hook}
    movq 32(%rsp),%rdi
    callq *40(%rsp)
    cmpq 24(%rsp),%rax
    jne 1f
    cmpq $134086656,16(%rsp)
    jne 1f
    cmpq $65536,8(%rsp)
    jne 1f
    cmpq $16,0(%rsp)
    jne 1f
    addq $48,%rsp
    popq %rbp
    retq
1: ud2
"""
 if v=='v2':
    nm=re.search(r'(?m)^(_R\w+24compact_batch_bytes_mchg_lvm_v2):',s)[1]
    test+=f'.text\n.globl wire_cost\nwire_cost: jmp {nm}\n'
    test=s[:s.index('\t.section .rodata.rf50_')]+test
 Path(f'test-{v}.s').write_text(test)
src="""
typedef unsigned long U;
extern int printf(const char*,...);
extern U wire_cost(U*,U,U,U,U,U);
typedef U (*Fn)(U*,U);
"""
src+=''.join(f'extern U {name}(U*,U);\n' for name in names)
src+='Fn fns[]={'+','.join(names)+'};\n'
src+='long tiers[][2]='+str(m['second']).replace('[','{').replace(']','}')+';\n'
src+='long widths[3][26]='+str(w).replace('[','{').replace(']','}')+';\n'
src+="""
static U rng=5792754;
static U pop(U* x,U n){U j=0;for(U i=0;i<n;i++)if(!i||x[i]!=x[i-1])x[j++]=x[i];return j;}
static U ref(U* pos,U n,U ht,U tree){
    U x[32]={0};
    for(U i=0;i<n;i++){
        U j=i;for(;j&&x[j-1]>pos[i];j--)x[j]=x[j-1];
        x[j]=pos[i];
    }
    n=pop(x,n);
    U sz=(tree==2?240*n:0);
    for(U d=ht;d;d--){
        for(U i=0;i<n;i++)x[i]>>=1;
        U p=pop(x,n);
        sz+=(2*p-n)*widths[tree][d-1]; n=p;
    }
    return sz;
}
int main(){
    U vec[3]={0}, ctx[5]={(U)vec,29739}, args[5]={0,0,0,0,(U)ctx},j=0;
    for(U i=0;i<=29740;i++){
        while((j+1)<sizeof(tiers)/sizeof(*tiers)&&tiers[j+1][0]<=i)j++;
        vec[2]=i;
        for(int f=0;f<6;f++){
            if(fns[f](args,0)!=11267)return 10+f;
            if(i<=11267&&fns[f](args,1)!=tiers[j][1])return 20+f;
            if(fns[f](args,2)!=(i<=29739?29739-i:0))return 30+f;
        }
    }
    printf("6 call sites, all length budgets, immediate and callback thresholds OK\\n");
    for(U k=0;k<3;k++){
        U x[32], n=k==0?21:k==1?17:14,ht=26-k;
        for(int r=0;r<1536;r++){
            for(int j=0;j<n;j++){
                rng=rng*6364136223846793005ul+1;
                x[j]=(rng>>(64-ht))>>((r%17==0)?(r%ht):0);
                if(j&&r%19==0)x[j]=x[0];
            }
            U want=ref(x,n,ht,k);
            U got=wire_cost(x,n,k,ht,ht,k==2?240:0);
            if(got!=want){printf("tree %lu row %d expected %lu got %lu\\n",k,r,want,got);return 42;}
        }
    }
    printf("4608 independent opening lengths match the portable x86-64 prover\\n");
    return 0;
}
"""
Path('test-calls.c').write_text(src)
