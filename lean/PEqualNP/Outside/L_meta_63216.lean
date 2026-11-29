import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63216_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [4, 16]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [17, 20]⟩], 21⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951781 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_63216_aux

theorem PEqualNP.Outside.L_meta_63216 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12951781 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_63216_aux.C, PEqualNP.Outside.L_meta_63216_aux.fan, PEqualNP.Outside.L_meta_63216_aux.back, by decide, PEqualNP.Outside.L_meta_63216_aux.rep⟩
