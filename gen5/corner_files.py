"""Writes PowersFive/Low/Corner/R<n>.lean, n = 1..6: the data of a region (from corner_data.py) and the kernel checks."""
import sys, re; sys.path.insert(0,'gen5')
from corner_data import region
TXT={1:'`a = 2/3 - d ≤ 2/3`, `ze = s (4/5 d + q/10)`',2:'`a = 2/3 - d ≤ 2/3`, `ze = 4/5 d + q/10 + z\'`',3:'`a = 2/3 + u q/20`, `ze = s q/10`',4:'`a = 2/3 + u q/20`, `ze = q/10 + z\'`',
 5:'`a = 2/3 + q/20 + d\'\'`, `ze = s (q + d)/5`',6:'`a = 2/3 + q/20 + d\'\'`, `ze = (q + d)/5 + z\'`'}
def wrap(s,n=158):
    if len(s)<=n: return s
    out=[];cur=''
    for tok in s.split(' '):
        if cur and len(cur)+len(tok)+1>n: out.append(cur); cur='  '+tok
        else: cur=cur+(' ' if cur else '')+tok
    return '\n'.join(out+[cur])
def make(n):
    body=region(n).rstrip('\n').split('\n'); assert body[0]=='namespace R%d'%n and body[-1]=='end R%d'%n
    return f'''import PowersFive.Low.Corner.Region

/-!
# Region {n} of the corner: {TXT[n]}

Written by `gen5/corner_files.py`. The box variables are `v 0 = 100 q`, `v 1` for `d` (or `u`), `v 2` for `ze`, `v 3` for `th`, `v 4` for the constant `lam`. The two theorems at the
end check, in the kernel, that all Bernstein coefficients of the conditions are nonnegative.
-/

set_option maxRecDepth 100000

namespace PowersFive.Low.Corner.R{n}

'''+'\n'.join(wrap(l) for l in body[1:-1])+f'''

theorem main_ok : chkL ⟨344, 17, 17, 6, 5, 1⟩ [reg.main tyL eyL] = true := by decide +kernel

theorem side_ok : chkL ⟨192, 7, 6, 2, 2, 1⟩ (reg.side tyL eyL) = true := by decide +kernel

/-- All conditions hold in the box. -/
theorem good {{v : ℕ → ℝ}} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : reg.Good v :=
  ⟨fun _ he => re_nonneg side_ok he hv, re_nonneg main_ok (List.mem_singleton_self _) hv⟩

'''+('''/-- Room for the gain in the type `(4, 0, 0, 1)`. -/
theorem gain_ok : chkL ⟨192, 7, 6, 2, 2, 1⟩ [reg.sE ⟨44, 4, 0, 0, 1, 5, 31, 0, 0, 34⟩ - c 1 6000 * q] = true := by decide +kernel

theorem gain {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : 0 ≤ (reg.sE ⟨44, 4, 0, 0, 1, 5, 31, 0, 0, 34⟩ - c 1 6000 * q).re v :=
  re_nonneg gain_ok (List.mem_singleton_self _) hv

''' if n==5 else '')+f'''end PowersFive.Low.Corner.R{n}
'''
for n in map(int,sys.argv[1:] or '123456'): open('PowersFive/Low/Corner/R%d.lean'%n,'w').write(make(n))
