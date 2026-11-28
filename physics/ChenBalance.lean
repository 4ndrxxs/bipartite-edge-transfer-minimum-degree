import EdgeWalk
import ChenOrbit

/-! Lift the integer interface certificate to the complex walk on individual
edges by counting the two groups of neighbors at each vertex. -/
namespace ChenOrbit

open Finset BipartiteEdgeWalk
open scoped BigOperators
noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def lifted (label : E → Fin 16) (t : ℕ) (e : E) : ℂ :=
  (frame t (label e) : ℂ) / 180

private theorem previous_ne : ∀ v : Fin 16, v - 1 ≠ v := by decide
private theorem width_positive : ∀ v : Fin 16, 0 < widthData v := by decide

theorem lift_reflection (s : E → V) (center : V → Fin 16) (label : E → Fin 16)
    (parity time : ℕ) (balance : Balanced parity time)
    (position : ∀ e, center (s e) = centerAt parity (label e))
    (cover : ∀ e, label e = center (s e) - 1 ∨ label e = center (s e))
    (incoming : ∀ v, ((fiber s v).filter fun e => label e = center v - 1).card =
      widthData (center v - 1))
    (outgoing : ∀ v, ((fiber s v).filter fun e => label e = center v).card =
      widthData (center v + 1)) :
    reflect s (lifted label time) = lifted label (time + 1) := by
  funext e
  let v := s e
  let c := center v
  let A := (fiber s v).filter fun j => label j = c - 1
  let B := (fiber s v).filter fun j => label j = c
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j ha hb
    exact previous_ne c ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have parts : A ∪ B = fiber s v := by
    ext j
    constructor
    · intro hj
      rcases mem_union.mp hj with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro hj
      have hv : s j = v := (mem_filter.mp hj).2
      rcases cover j with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hj, by simpa [c, hv] using h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hj, by simpa [c, hv] using h⟩)
  have aCard : A.card = widthData (c - 1) := incoming v
  have bCard : B.card = widthData (c + 1) := outgoing v
  have dCard : degree s v = widthData (c - 1) + widthData (c + 1) := by
    change (fiber s v).card = _
    rw [← parts, card_union_of_disjoint disjoint, aCard, bCard]
  have blockSum (D : Finset E) (i : Fin 16) (same : ∀ j ∈ D, label j = i) :
      (∑ j ∈ D, lifted label time j) = (D.card : ℂ) * (frame time i : ℂ) / 180 := by
    calc
      _ = ∑ _j ∈ D, (frame time i : ℂ) / 180 := by
        apply sum_congr rfl
        intro j hj
        rw [lifted, same j hj]
      _ = _ := by simp [nsmul_eq_mul, mul_div_assoc]
  have total : mass s (lifted label time) v =
      (widthData (c - 1) : ℂ) * (frame time (c - 1) : ℂ) / 180 +
      (widthData (c + 1) : ℂ) * (frame time c : ℂ) / 180 := by
    unfold mass
    rw [← parts, sum_union disjoint,
      blockSum A (c - 1) (fun _ h => (mem_filter.mp h).2),
      blockSum B c (fun _ h => (mem_filter.mp h).2), aCard, bCard]
  have recurrence := balance (label e)
  change (↑(widthData (centerAt parity (label e) - 1)) +
      ↑(widthData (centerAt parity (label e) + 1)) : ℤ) *
      (frame (time + 1) (label e) + frame time (label e)) = _ at recurrence
  rw [← position e] at recurrence
  have equation :
      ((widthData (c - 1) : ℂ) + (widthData (c + 1) : ℂ)) *
        ((frame (time + 1) (label e) : ℂ) + (frame time (label e) : ℂ)) =
      2 * ((widthData (c - 1) : ℂ) * (frame time (c - 1) : ℂ) +
        (widthData (c + 1) : ℂ) * (frame time c : ℂ)) := by
    exact_mod_cast recurrence
  have nonzero : (widthData (c - 1) : ℂ) + (widthData (c + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left (width_positive (c - 1)) _).ne'
  change 2 * mass s (lifted label time) v / (degree s v : ℂ) -
    (frame time (label e) : ℂ) / 180 = (frame (time + 1) (label e) : ℂ) / 180
  rw [total, dCard, Nat.cast_add]
  field_simp [nonzero]
  linear_combination -equation

end
end ChenOrbit
