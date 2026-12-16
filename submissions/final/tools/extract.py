"""Keep the actual task bodies, use test callees, lower AVX-512 copy to SSE2 for Blink."""
from pathlib import Path
import re,sys
targets={'copy_unaligned_raw':'unaligned','5tables3_':'table','5tables5_':'table','5Round3add':'acc','8layer_in':'layer','10rows_bcast':'rows','5Round4folds0_':'fold'}
portable='--portable' in sys.argv[3:]
print('.text')
for path,prefix in zip(sys.argv[1:],['old','new']):
 data=Path(path).read_text().splitlines()
 for n in [612,619,623,683]:
  start=data.index('.Lfunc_begin%d:'%n)
  stop=data.index('.Lfunc_end%d:'%n)
  sym=prefix+str(n)
  print('.p2align 5\n.globl '+sym+'\n'+sym+':')
  for line in data[start:stop]:
   if '.Lanon' in line or '.cfi' in line or portable and 'vzeroupper' in line: continue
   if 'callq' in line:
    dest=next((v for k,v in targets.items() if k in line),'fault')
    if dest=='fault': assert any(k in line for k in ['panic','index_fail'])
    print('callq '+dest)
   elif portable and 'mulxq' in line:
    assert line.strip()=='mulxq\t%rax, %rax, %rax'
    print('pushq %rdx\nmulq %rdx\nmovq %rdx,%rax\npopq %rdx')
   elif portable and 'vmovups' in line:
    m=re.search(r'(\d*)\(%rsi,%rax\), %zmm(\d+)',line); assert m
    for i in range(4):
     print(f'movdqu {int(m[1] or 0)+16*i}(%rsi,%rax), %xmm0\nmovdqu %xmm0, scratch+{int(m[2])*64+16*i}(%rip)')
   elif portable and 'vmovntdq' in line:
    m=re.search(r'%zmm(\d+), (\d*)(\(.*\))',line); assert m
    for i in range(4):
     print(f'movdqu scratch+{int(m[1])*64+16*i}(%rip), %xmm0\nmovdqu %xmm0, {int(m[2] or 0)+16*i}{m[3]}')
   else:
    print(line.replace('.L','.L'+prefix))
print('.section .note.GNU-stack,"",@progbits')
