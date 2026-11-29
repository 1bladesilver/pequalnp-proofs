import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64732_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨.and, [3, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [20, 22]⟩, ⟨.and, [19, 23]⟩], 24⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem back : NestedCover.ReadsBack 10 C := by
  unfold NestedCover.ReadsBack; decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324578 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_64732_aux

theorem PEqualNP.Outside.L_meta_64732 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324578 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64732_aux.C, PEqualNP.Outside.L_meta_64732_aux.fan, PEqualNP.Outside.L_meta_64732_aux.back, by decide, PEqualNP.Outside.L_meta_64732_aux.rep⟩
