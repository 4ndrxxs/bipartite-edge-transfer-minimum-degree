import Mathlib

/-! Chen, Godsil, Sobchuk and Zhan's bipartite edge walk. The two endpoint
maps give the vertex partitions of the edge set. Each reflection subtracts
the incident amplitude from twice its mean at the relevant vertex. The
ordinary graph of the incidence data is defined at the end of the file. -/

namespace BipartiteEdgeWalk

noncomputable section
set_option linter.unusedSectionVars false

open Finset Function
open scoped BigOperators

variable {E L R V : Type*} [Fintype E] [DecidableEq E]
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable [Fintype V] [DecidableEq V]

def fiber (side : E → V) (u : V) : Finset E := univ.filter (fun a => side a = u)

def degree (side : E → V) (u : V) : ℕ := (fiber side u).card

def mass (side : E → V) (v : E → ℂ) (u : V) : ℂ := ∑ a ∈ fiber side u, v a

def reflect (side : E → V) (v : E → ℂ) (a : E) : ℂ :=
  2 * mass side v (side a) / degree side (side a) - v a

def walk (left : E → L) (right : E → R) (v : E → ℂ) : E → ℂ :=
  reflect left (reflect right v)

def delta (a : E) (e : E) : ℂ := if e = a then 1 else 0

private theorem degree_pos (side : E → V) (hs : Surjective side) (u : V) :
    0 < degree side u := by
  obtain ⟨a, ha⟩ := hs u
  exact Finset.card_pos.mpr ⟨a, by simp [fiber, ha]⟩

private theorem mass_sum (side : E → V) (v : E → ℂ) :
    ∑ u, mass side v u = ∑ a, v a := by
  exact Finset.sum_fiberwise_of_maps_to (s := (univ : Finset E)) (t := (univ : Finset V))
    (g := side) (fun _ _ => mem_univ _) v

private theorem mass_reflect (side : E → V) (hs : Surjective side) (v : E → ℂ) (u : V) :
    mass side (reflect side v) u = mass side v u := by
  have hd : (degree side u : ℂ) ≠ 0 := by exact_mod_cast (degree_pos side hs u).ne'
  change (∑ a ∈ fiber side u, _) = _
  calc
    _ = ∑ a ∈ fiber side u, (2 * mass side v u / degree side u - v a) := by
      apply sum_congr rfl
      intro a ha
      simp only [fiber, mem_filter, mem_univ, true_and] at ha
      simp only [reflect, ha]
    _ = _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      change degree side u * (2 * mass side v u / degree side u) - mass side v u = _
      field_simp
      ring

private theorem reflect_sum (side : E → V) (hs : Surjective side) (v : E → ℂ) :
    ∑ a, reflect side v a = ∑ a, v a := by
  rw [← mass_sum side (reflect side v), ← mass_sum side v]
  simp only [mass_reflect side hs]

private theorem sum_iterate {α β : Type*} (f : α → α) (g : α → β) (h : ∀ a, g (f a) = g a)
    (k : ℕ) (a : α) : g (f^[k] a) = g a := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [iterate_succ_apply', h] using ih

private theorem walk_sum {left : E → L} {right : E → R}
    (hl : Surjective left) (hr : Surjective right) (v : E → ℂ) :
    ∑ e, walk left right v e = ∑ e, v e := by
  simp only [walk, reflect_sum left hl, reflect_sum right hr]

/-- Transfer between standard edge states at integer time, allowing a unit phase. -/
def PerfectAt (left : E → L) (right : E → R) (a b : E) (k : ℕ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ (walk left right)^[k] (delta a) = z • delta b

/-- The coordinate sum of a standard edge state is one and each reflection
preserves it, so a transfer between two such states has phase one. -/
theorem exact_of_perfectAt {left : E → L} {right : E → R}
    (hl : Surjective left) (hr : Surjective right) {a b : E} {k : ℕ}
    (h : PerfectAt left right a b k) :
    (walk left right)^[k] (delta a) = delta b := by
  obtain ⟨z, _, eq⟩ := h
  have total := sum_iterate (walk left right) (fun v => ∑ e, v e)
    (walk_sum hl hr) k (delta a)
  rw [eq] at total
  have hz : z = 1 := by simpa [delta] using total
  simpa [hz] using eq

section SimpleGraphs

open SimpleGraph
open scoped Classical

/-- The ordinary undirected simple graph of the bipartite incidence relation. -/
def incidenceGraph (left : E → L) (right : E → R) : SimpleGraph (L ⊕ R) where
  Adj a b := match a,b with
    | .inl x,.inr y | .inr y,.inl x => ∃ e, left e = x ∧ right e = y
    | _,_ => False
  symm := ⟨by rintro (x|x) (y|y) h <;> exact h⟩
  loopless := ⟨by rintro (x|x) h <;> exact h⟩

private theorem neighbor_left (left : E → L) (right : E → R) (v : L) :
    (incidenceGraph left right).neighborFinset (.inl v) =
      (univ.filter (fun e => left e = v)).image (fun e => Sum.inr (α := L) (right e)) := by
  classical
  ext w
  rw [mem_neighborFinset]
  cases w <;> simp [incidenceGraph]

private theorem neighbor_right (left : E → L) (right : E → R) (v : R) :
    (incidenceGraph left right).neighborFinset (.inr v) =
      (univ.filter (fun e => right e = v)).image (fun e => Sum.inl (β := R) (left e)) := by
  classical
  ext w
  rw [mem_neighborFinset]
  cases w <;> simp [incidenceGraph, and_comm]

theorem degree_graph_left (left : E → L) (right : E → R)
    (hs : Injective (fun a => (left a, right a))) (v : L) :
    (incidenceGraph left right).degree (.inl v) = (univ.filter (fun e => left e = v)).card := by
  classical
  rw [← card_neighborFinset_eq_degree, neighbor_left, card_image_iff]
  intro a ha b hb h
  apply hs
  have hal : left a = v := (mem_filter.mp ha).2
  have hbl : left b = v := (mem_filter.mp hb).2
  exact Prod.ext (hal.trans hbl.symm) (Sum.inr.inj h)

theorem degree_graph_right (left : E → L) (right : E → R)
    (hs : Injective (fun a => (left a, right a))) (v : R) :
    (incidenceGraph left right).degree (.inr v) = (univ.filter (fun e => right e = v)).card := by
  classical
  rw [← card_neighborFinset_eq_degree, neighbor_right, card_image_iff]
  intro a ha b hb h
  apply hs
  have har : right a = v := (mem_filter.mp ha).2
  have hbr : right b = v := (mem_filter.mp hb).2
  exact Prod.ext (Sum.inl.inj h) (har.trans hbr.symm)

theorem edges_graph (left : E → L) (right : E → R)
    (hs : Injective (fun a => (left a, right a))) :
    Nat.card (incidenceGraph left right).edgeSet = Fintype.card E := by
  classical
  let g := incidenceGraph left right
  let edge : E → Sym2 (L ⊕ R) := fun a => s(Sum.inl (left a), Sum.inr (right a))
  have image : g.edgeFinset = univ.image edge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet]
      cases u <;> cases v <;> simp [edge, g, incidenceGraph]
  have hinj : Injective edge := by
    intro a b h
    apply hs
    simpa [edge, Sym2.eq_iff] using h
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, show (incidenceGraph left right).edgeFinset =
    univ.image edge from image, card_image_of_injective _ hinj, card_univ]

end SimpleGraphs

end
end BipartiteEdgeWalk
