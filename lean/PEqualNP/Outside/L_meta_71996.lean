import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71996_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [18, 19]⟩], 20⟩

theorem fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565473 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_71996_aux

theorem PEqualNP.Outside.L_meta_71996 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565473 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_71996_aux.C, PEqualNP.Outside.L_meta_71996_aux.fan, PEqualNP.Outside.L_meta_71996_aux.back, by decide, PEqualNP.Outside.L_meta_71996_aux.rep⟩
