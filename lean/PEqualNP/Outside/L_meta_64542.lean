import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64542_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292899 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64542_aux

theorem PEqualNP.Outside.L_meta_64542 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292899 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64542_aux.C, PEqualNP.Outside.L_meta_64542_aux.fan, PEqualNP.Outside.L_meta_64542_aux.back, by decide, PEqualNP.Outside.L_meta_64542_aux.rep⟩
