import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64292_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [15, 19]⟩], 20⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161893 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64292_aux

theorem PEqualNP.Outside.L_meta_64292 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161893 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64292_aux.C, PEqualNP.Outside.L_meta_64292_aux.fan, PEqualNP.Outside.L_meta_64292_aux.back, by decide, PEqualNP.Outside.L_meta_64292_aux.rep⟩
