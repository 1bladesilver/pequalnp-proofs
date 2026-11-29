import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64318_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [5, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162951 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64318_aux

theorem PEqualNP.Outside.L_meta_64318 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162951 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64318_aux.C, PEqualNP.Outside.L_meta_64318_aux.fan, PEqualNP.Outside.L_meta_64318_aux.back, by decide, PEqualNP.Outside.L_meta_64318_aux.rep⟩
