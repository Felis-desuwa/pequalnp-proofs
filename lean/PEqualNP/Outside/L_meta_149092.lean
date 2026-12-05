import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149092

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Six gates computing x0 and x1 and x2 and x5 and (x3 or not x4); the output is wire 11.
def circ : Circuit :=
  ⟨[⟨GateOp.and, [2, 0]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.and, [10, 5]⟩], 11⟩

theorem circ_eval (b0 b1 b2 b3 b4 b5 : Bool) :
    circ.eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
      (9223513324098945024 : ℕ).testBit (tableIndex ![b0, b1, b2, b3, b4, b5]) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem circ_size : circ.size ≤ 6 := by decide

end PEqualNP.Outside.L_meta_149092

theorem PEqualNP.Outside.L_meta_149092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223513324098945024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149092.circ, PEqualNP.Outside.L_meta_149092.circ_fan,
    PEqualNP.Outside.L_meta_149092.circ_size, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact PEqualNP.Outside.L_meta_149092.circ_eval _ _ _ _ _ _
