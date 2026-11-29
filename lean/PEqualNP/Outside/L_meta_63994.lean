import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63994_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [12, 17]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [15, 21]⟩], 22⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214695 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63994_aux

theorem PEqualNP.Outside.L_meta_63994 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214695 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63994_aux.C, PEqualNP.Outside.L_meta_63994_aux.fan, PEqualNP.Outside.L_meta_63994_aux.back, by decide, PEqualNP.Outside.L_meta_63994_aux.rep⟩
