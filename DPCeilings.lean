import DPCeil
import DPMaxA
import DPMaxB
import DPMaxC
import DPMaxD
import DPMaxE
import DPMaxG

namespace LongReplay.GridMax

/-- All six printed upper bounds in checked.log, including their rounding. -/
theorem six_ceilings :
    Ceiling spaceA 33499024 (67/2000) ∧
    Ceiling spaceB 9998638 (1/100) ∧
    Ceiling spaceC 138988625 (139/1000) ∧
    Ceiling spaceD 6997764 (7/1000) ∧
    Ceiling spaceE 124283275 (63/500) ∧
    Ceiling spaceG 27483909 (11/400) :=
  ⟨ceiling_of_result maxA (by decide) (by decide) (by norm_num),
   ceiling_of_result maxB (by decide) (by decide) (by norm_num),
   ceiling_of_result maxC (by decide) (by decide) (by norm_num),
   ceiling_of_result maxD (by decide) (by decide) (by norm_num),
   ceiling_of_result maxE (by decide) (by decide) (by norm_num),
   ceiling_of_result maxG (by decide) (by decide) (by norm_num)⟩

#print axioms six_ceilings
end LongReplay.GridMax
