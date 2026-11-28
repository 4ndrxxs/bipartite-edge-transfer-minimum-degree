import EdgeWalk

/-!
# The sixteen-layer graph

The layer widths repeat after eight layers. Each interface is complete bipartite.
Edges are numbered by interface, then by their first and second vertices in
cyclic layer order. Vertices of each color are numbered in layer order.
-/

namespace ChenWitness

open BipartiteEdgeWalk

def prev (i : Fin 16) : Fin 16 := i - 1
def «next» (i : Fin 16) : Fin 16 := i + 1

def width (i : Fin 16) : ℕ :=
  match i.val % 8 with
  | 0 | 1 => 1
  | 2 | 4 | 6 => 5
  | 3 | 5 => 3
  | _ => 9

/-- First edge number in the interface from layer i to layer i+1. -/
private def edgeStart (i : Fin 16) : ℕ :=
  120 * (i.val / 8) + ![0, 1, 6, 21, 36, 51, 66, 111] (Fin.ofNat 8 i.val)

/-- First vertex number of layer i within its own color. -/
private def vertexStart (i : Fin 16) : ℕ :=
  16 * (i.val / 8) + ![0, 0, 1, 1, 6, 4, 11, 7] (Fin.ofNat 8 i.val)

/-- Interface containing an edge. Interface 15 ends at layer 0. -/
def label (e : Fin 240) : Fin 16 :=
  let k := e.val % 120
  let i := if k < 36 then
    if k < 6 then (if k < 1 then 0 else 1) else (if k < 21 then 2 else 3)
  else
    if k < 66 then (if k < 51 then 4 else 5) else (if k < 111 then 6 else 7)
  Fin.ofNat 16 (8 * (e.val / 120) + i)

private def firstVertex (e : Fin 240) : Fin 32 :=
  let i := label e
  Fin.ofNat 32 (vertexStart i + (e.val - edgeStart i) / width («next» i))

private def secondVertex (e : Fin 240) : Fin 32 :=
  let i := label e
  Fin.ofNat 32 (vertexStart («next» i) + (e.val - edgeStart i) % width («next» i))

def left (e : Fin 240) : Fin 32 :=
  if (label e).val % 2 = 0 then firstVertex e else secondVertex e

def right (e : Fin 240) : Fin 32 :=
  if (label e).val % 2 = 1 then firstVertex e else secondVertex e

def leftLayer (v : Fin 32) : Fin 16 :=
  let k := v.val % 16
  Fin.ofNat 16 (8 * (v.val / 16) + (if k < 1 then 0 else if k < 6 then 2 else if k < 11 then 4 else 6))

def rightLayer (v : Fin 32) : Fin 16 :=
  let k := v.val % 16
  Fin.ofNat 16 (8 * (v.val / 16) + (if k < 1 then 1 else if k < 4 then 3 else if k < 7 then 5 else 7))

def source : Fin 240 := 0
def target : Fin 240 := 120

def incoming (s : Fin 240 → Fin 32) (center : Fin 32 → Fin 16) (v : Fin 32) : Finset (Fin 240) :=
  (fiber s v).filter fun e => label e = prev (center v)

def outgoing (s : Fin 240 → Fin 32) (center : Fin 32 → Fin 16) (v : Fin 32) : Finset (Fin 240) :=
  (fiber s v).filter fun e => label e = center v

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem source_ne_target : source ≠ target := by decide

theorem label_zero_iff : ∀ e : Fin 240, label e = 0 ↔ e = source := by decide

theorem label_eight_iff : ∀ e : Fin 240, label e = 8 ↔ e = target := by decide

theorem left_center : ∀ e : Fin 240,
    leftLayer (left e) = (if (label e).val % 2 = 0 then label e else «next» (label e)) := by decide

theorem right_center : ∀ e : Fin 240,
    rightLayer (right e) = (if (label e).val % 2 = 1 then label e else «next» (label e)) := by decide

theorem left_label_cases : ∀ e : Fin 240,
    label e = prev (leftLayer (left e)) ∨ label e = leftLayer (left e) := by decide

theorem right_label_cases : ∀ e : Fin 240,
    label e = prev (rightLayer (right e)) ∨ label e = rightLayer (right e) := by decide

/-- Recover the edge number from its two endpoints, oriented in cyclic order. -/
private def edgeNumber (u v : Fin 32) : ℕ :=
  let i := leftLayer u
  let j := rightLayer v
  let x := u.val - vertexStart i
  let y := v.val - vertexStart j
  if «next» i = j then edgeStart i + x * width j + y else edgeStart j + y * width i + x

private theorem edgeNumber_endpoints : ∀ e : Fin 240, edgeNumber (left e) (right e) = e.val := by decide

theorem endpoints_injective : Function.Injective (fun e => (left e, right e)) := by
  intro e f h
  apply Fin.ext
  simpa only [edgeNumber_endpoints] using congrArg (fun p => edgeNumber p.1 p.2) h

theorem left_surjective : Function.Surjective left := by
  change ∀ u : Fin 32, ∃ e : Fin 240, left e = u
  decide

theorem right_surjective : Function.Surjective right := by
  change ∀ v : Fin 32, ∃ e : Fin 240, right e = v
  decide

theorem left_incoming_card : ∀ v : Fin 32,
    (incoming left leftLayer v).card = width (prev (leftLayer v)) := by decide

theorem left_outgoing_card : ∀ v : Fin 32,
    (outgoing left leftLayer v).card = width («next» (leftLayer v)) := by decide

theorem right_incoming_card : ∀ v : Fin 32,
    (incoming right rightLayer v).card = width (prev (rightLayer v)) := by decide

theorem right_outgoing_card : ∀ v : Fin 32,
    (outgoing right rightLayer v).card = width («next» (rightLayer v)) := by decide

theorem left_degree_ge_four : ∀ v : Fin 32, 4 ≤ degree left v := by decide

theorem right_degree_ge_four : ∀ v : Fin 32, 4 ≤ degree right v := by decide

/-- The two summands are the two color classes of the ordinary incidence graph. -/
theorem graph_bipartite : (incidenceGraph left right).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
  rintro (u | u) (v | v) h
  · exact False.elim h
  · exact zero_ne_one
  · exact one_ne_zero
  · exact False.elim h

theorem ordinary_vertices : Fintype.card (Fin 32 ⊕ Fin 32) = 64 := by simp

theorem ordinary_edges : Nat.card (incidenceGraph left right).edgeSet = 240 := by
  simpa using edges_graph left right endpoints_injective

open scoped Classical in
theorem ordinary_degree_ge_four : ∀ v, 4 ≤ (incidenceGraph left right).degree v := by
  rintro (v | v)
  · rw [degree_graph_left left right endpoints_injective]
    exact left_degree_ge_four v
  · rw [degree_graph_right left right endpoints_injective]
    exact right_degree_ge_four v

open scoped Classical in
theorem attains_four : ∃ v, (incidenceGraph left right).degree v = 4 := by
  refine ⟨.inl 1, ?_⟩
  rw [degree_graph_left left right endpoints_injective]
  change degree left 1 = 4
  decide

open scoped Classical in
theorem minDegree_eq_four : (incidenceGraph left right).minDegree = 4 := by
  obtain ⟨v, hv⟩ := attains_four
  apply Nat.le_antisymm
  · exact ((incidenceGraph left right).minDegree_le_degree v).trans_eq hv
  · exact (incidenceGraph left right).le_minDegree_of_forall_le_degree 4 ordinary_degree_ge_four

private theorem predecessor_left : ∀ v : Fin 32, v ≠ 0 →
    ∃ e : Fin 240, left e = v ∧ (rightLayer (right e)).val < (leftLayer v).val := by decide

private theorem predecessor_right : ∀ v : Fin 32,
    ∃ e : Fin 240, right e = v ∧ (leftLayer (left e)).val < (rightLayer v).val := by decide

/-- Every non-root vertex has an incident edge leading down to an earlier layer. -/
theorem connected : (incidenceGraph left right).Connected := by
  let layer : Fin 32 ⊕ Fin 32 → Fin 16 := Sum.elim leftLayer rightLayer
  let root : Fin 32 ⊕ Fin 32 := .inl 0
  have descend (v : Fin 32 ⊕ Fin 32) (hv : v ≠ root) :
      ∃ u, (layer u).val < (layer v).val ∧ (incidenceGraph left right).Adj u v := by
    cases v with
    | inl v =>
      obtain ⟨e, he, hlt⟩ := predecessor_left v (fun h => hv (congrArg Sum.inl h))
      exact ⟨.inr (right e), hlt, e, he, rfl⟩
    | inr v =>
      obtain ⟨e, he, hlt⟩ := predecessor_right v
      exact ⟨.inl (left e), hlt, e, rfl, he⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, fun v => ?_⟩
  induction v using (measure fun v => (layer v).val).wf.induction with
  | h v ih =>
    by_cases hv : v = root
    · subst v
      exact .rfl
    · obtain ⟨u, hlt, hadj⟩ := descend v hv
      exact (ih u hlt).trans hadj.reachable

end ChenWitness
