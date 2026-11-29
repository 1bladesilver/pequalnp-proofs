import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71984_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.and, [22, 23]⟩], 24⟩

theorem fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563438 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_71984_aux

theorem PEqualNP.Outside.L_meta_71984 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563438 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_71984_aux.C, PEqualNP.Outside.L_meta_71984_aux.fan, PEqualNP.Outside.L_meta_71984_aux.back, by decide, PEqualNP.Outside.L_meta_71984_aux.rep⟩
