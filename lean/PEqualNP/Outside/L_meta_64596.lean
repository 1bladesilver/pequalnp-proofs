import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64596_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295015 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64596_aux

theorem PEqualNP.Outside.L_meta_64596 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18295015 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64596_aux.C, PEqualNP.Outside.L_meta_64596_aux.fan, PEqualNP.Outside.L_meta_64596_aux.back, by decide, PEqualNP.Outside.L_meta_64596_aux.rep⟩
