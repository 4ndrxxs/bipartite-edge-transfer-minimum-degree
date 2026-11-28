import ChenBalance
import ChenGraph

/-! Perfect transfer between two individual standard edge states in the
simple 64-vertex bipartite graph of minimum degree four. -/
namespace ChenWitness

open BipartiteEdgeWalk ChenOrbit
noncomputable section

private theorem width_agrees : ∀ i, width i = widthData i := by decide

private theorem odd_reflection (k : Fin 60) :
    reflect right (lifted label (2 * k.val)) = lifted label (2 * k.val + 1) := by
  apply lift_reflection right rightLayer label 1 (2 * k.val) (odd_layer_steps k)
  · exact right_center
  · exact right_label_cases
  · intro v
    exact (right_incoming_card v).trans (width_agrees _)
  · intro v
    exact (right_outgoing_card v).trans (width_agrees _)

private theorem even_reflection (k : Fin 60) :
    reflect left (lifted label (2 * k.val + 1)) = lifted label (2 * k.val + 1 + 1) := by
  apply lift_reflection left leftLayer label 0 (2 * k.val + 1) (even_layer_steps k)
  · exact left_center
  · exact left_label_cases
  · intro v
    exact (left_incoming_card v).trans (width_agrees _)
  · intro v
    exact (left_outgoing_card v).trans (width_agrees _)

private theorem trajectory (k : ℕ) (hk : k ≤ 60) :
    (walk left right)^[k] (lifted label 0) = lifted label (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin 60 := ⟨k, by omega⟩
    rw [Function.iterate_succ_apply', ih (by omega)]
    change reflect left (reflect right (lifted label (2 * j.val))) = _
    rw [odd_reflection j, even_reflection j]
    rfl

private theorem starts_at_source : lifted label 0 = delta source := by
  funext e
  by_cases h : e = source <;> simp [lifted, first_frame, label_zero_iff, delta, h]

private theorem ends_at_target : lifted label 60 = delta target := by
  funext e
  by_cases h : e = target <;> simp [lifted, target_frame, label_eight_iff, delta, h]

/-- Thirty integer steps give equality in the complex edge space with phase +1. -/
theorem at_thirty : (walk left right)^[30] (delta source) = delta target := by
  rw [← starts_at_source]
  exact (trajectory 30 (by decide)).trans ends_at_target

/-- The starting edge state returns after sixty steps. -/
theorem at_sixty : (walk left right)^[60] (delta source) = delta source := by
  calc (walk left right)^[60] (delta source) = lifted label 120 := by
         rw [← starts_at_source]
         exact trajectory 60 (by decide)
       _ = delta source := by
         funext e
         by_cases h : e = source <;> simp [lifted, return_frame, label_zero_iff, delta, h]

theorem reverse_at_thirty : (walk left right)^[30] (delta target) = delta source := by
  have h := at_sixty
  change (walk left right)^[30 + 30] (delta source) = delta source at h
  rwa [Function.iterate_add_apply, at_thirty] at h

private theorem full_amplitude (k : ℕ) (hk : k ≤ 60) (b : Fin 240)
    (hit : (walk left right)^[k] (delta source) = delta b) :
    frame (2 * k) (label b) = 180 := by
  rw [← starts_at_source, trajectory k hk] at hit
  have hb : (frame (2 * k) (label b) : ℂ) / 180 = 1 := by
    simpa [lifted, delta] using congrFun hit b
  have hc : (frame (2 * k) (label b) : ℂ) = 180 := by
    simpa only [one_mul] using (div_eq_iff (by norm_num : (180 : ℂ) ≠ 0)).mp hb
  exact_mod_cast hc

theorem first_transfer (k : ℕ) (hk : k < 30) :
    (walk left right)^[k] (delta source) ≠ delta target := by
  intro hit
  have h := full_amplitude k (by omega) target hit
  rw [(label_eight_iff target).mpr rfl] at h
  exact no_early_target ⟨k, hk⟩ h

theorem first_return (k : ℕ) (hk : 0 < k) (hlt : k < 60) :
    (walk left right)^[k] (delta source) ≠ delta source := by
  intro hit
  have h := full_amplitude k (by omega) source hit
  rw [(label_zero_iff source).mpr rfl] at h
  exact no_early_return ⟨k, hlt⟩ hk h

theorem no_earlier_perfect_transfer (k : ℕ) (hk : k < 30) :
    ¬ PerfectAt left right source target k :=
  fun hit => first_transfer k hk (exact_of_perfectAt left_surjective right_surjective hit)

theorem no_earlier_perfect_return (k : ℕ) (hk : 0 < k) (hlt : k < 60) :
    ¬ PerfectAt left right source source k :=
  fun hit => first_return k hk hlt (exact_of_perfectAt left_surjective right_surjective hit)

open scoped Classical in
/-- A connected simple bipartite graph of minimum degree four, with 64
vertices and 240 distinct edges, exhibiting perfect edge transfer. -/
theorem minimum_degree_transfer :
    ∃ (l r : Fin 240 → Fin 32) (a b : Fin 240),
      Function.Injective (fun e => (l e, r e)) ∧
      Function.Surjective l ∧ Function.Surjective r ∧
      (incidenceGraph l r).Connected ∧ (incidenceGraph l r).IsBipartite ∧
      Fintype.card (Fin 32 ⊕ Fin 32) = 64 ∧
      Nat.card (incidenceGraph l r).edgeSet = 240 ∧
      (incidenceGraph l r).minDegree = 4 ∧
      a ≠ b ∧ (walk l r)^[30] (delta a) = delta b :=
  ⟨left, right, source, target, endpoints_injective, left_surjective, right_surjective,
    connected, graph_bipartite, ordinary_vertices, ordinary_edges, minDegree_eq_four,
    source_ne_target, at_thirty⟩

end
end ChenWitness
