"""Derive the integer policy and apply it to the GNU assembly sources published in PR 466."""
from select64 import *
import shutil
CAP=51199-21460
cost,cut,p=stop(A,CAP,t[0],lambda rem:mid(rem)[0])
# A lookup for every integer length, including unreachable lengths.
lookup=[mid(CAP-i)[1] for i in range(cut+1)]
assert min(lookup)>0 and max(lookup)<=max(a for a,_ in B)
assert all(last(CAP-i-y)<float('inf') for i,y in enumerate(lookup))
# Compact the constant prefix and common runs. Each segment ends just before the next key.
keys=[]
for i,x in enumerate(lookup):
 if not keys or keys[-1][1]!=x:keys.append((i,x))
summary=dict(first=cut,second=keys,subtotal=CAP,front=21460,expected=cost,minimum_pass=[p,min(mid(CAP-i)[2] for i in range(cut+1)),min(t[2]/last(CAP-i-y) for i,y in enumerate(lookup))])
Path('policy.json').write_text(json.dumps(summary,indent=1)+'\n')
print('cap',CAP,'first',cut,'middle transitions',len(keys),'mean work',cost,'probabilities',summary['minimum_pass'],flush=True)
assert cut==11267
# Insert at the two call sites in r3core::open6::open_impl. The context address
# lives at 32(%rbp). First field points at the compact Vec, length at +16.
# The arguments are already pushed, and all input registers must be preserved.
def selector(v):
 first=keys[1][0]
 rows='\n'.join('\t.short '+', '.join(map(str,lookup[i:i+12])) for i in range(first,cut+1,12))
 return f"""
	.section .rodata.rf50_{v},"a",@progbits
	.p2align 1
.Lrf50_table_{v}:
{rows}
	.section .text.rf50_{v},"ax",@progbits
	.p2align 4
# Compute the next local cap with tree index rcx and used payload bytes r10.
# The result is in rax. Only r10 and r11 may be clobbered.
.Lrf50_select_{v}:
	movl ${cut}, %eax
	testq %rcx, %rcx
	je .Lrf50_end_{v}
	cmpq $1, %rcx
	jne .Lrf50_last_{v}
	movl ${lookup[0]}, %eax
	cmpq ${first}, %r10
	jb .Lrf50_end_{v}
	movl ${lookup[-1]}, %eax
	cmpq ${cut}, %r10
	ja .Lrf50_end_{v}
	leaq .Lrf50_table_{v}(%rip), %r11
	movzwl -{2*first}(%r11,%r10,2), %eax
	retq
.Lrf50_last_{v}:
	movl ${CAP}, %eax
	xorl %r11d, %r11d
	subq %r10, %rax
	cmovbq %r11, %rax
.Lrf50_end_{v}:
	retq
# The recall callback receives its fixed size threshold as the data argument.
.Lrf50_threshold_{v}:
	movq %rdi, %rax
	retq
"""
def patch(s,v):
 assert s.count('$37000,')==5 and s.count('$35629,')==2
 # Update the two u64 literals printed by the development layout report.
 assert s.count('\t.asciz\t"\\210\\220\\000\\000\\000\\000\\000"')==1
 s=s.replace('\t.asciz\t"\\210\\220\\000\\000\\000\\000\\000"', '\t.quad\t'+str(CAP))
 assert s.count('\t.asciz\t"\\\\\\344\\000\\000\\000\\000\\000"')==1
 s=s.replace('\t.asciz\t"\\\\\\344\\000\\000\\000\\000\\000"', '\t.quad\t'+str(51199))
 # Both the count of allowed payload sizes and that of full sizes change.
 s=s.replace('$37000,',f'${CAP},').replace('$35629,',f'${51199-22832+1},')
 call=r'(?m)^\tcallq\t_R\w+28draw_positions_recall_mchg_t_lvm_'+v+'$'
 def insert(m):
  a=s[m.start()-190:m.start()]
  b=s[m.end():m.end()+395]
  assert a.count('pushq')==6 and '32(%rbp)' in b and '24(%rcx)' in b
  return f"""# Strict 50 KiB policy. Six stack arguments are in place.
	movq 32(%rbp), %r10
	movq (%r10), %r10
	movq 16(%r10), %r10
	callq .Lrf50_select_{v}
	movq $134086656, 16(%rsp)
	movq %rax, 24(%rsp)
	movq %rax, 32(%rsp)
	leaq .Lrf50_threshold_{v}(%rip), %r11
	movq %r11, 40(%rsp)
"""+m.group()
 s,n=re.subn(call,insert,s)
 assert n==2
 return s+selector(v)
for v in ['v2','v4','v4p']:
 name=Path('prover')/f'prover-{v}.s'
 (Path('entry')/name).write_text(patch((Path('source')/name).read_text(),v))
for p in Path('source/prover').iterdir():
 if not p.name.startswith('prover-'):shutil.copy(p,'entry/prover')
