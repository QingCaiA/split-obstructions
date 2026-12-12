import SplitNine.Base
import Mathlib.Data.Fintype.Prod

/-!
# A cycle with a pair of triangles per arc

The central vertices are x i. On the directed edge from x i to x (nxt i)
put p i, then on x i, p i put r i. All statements include the closing arc.
-/

namespace SplitNine.Rings
open Finset
variable {m : ℕ}

abbrev Vertex (m : ℕ) := Fin 3 × Fin m

noncomputable def x (i : Fin m) : Vertex m := (0,i)
noncomputable def p (i : Fin m) : Vertex m := (1,i)
noncomputable def r (i : Fin m) : Vertex m := (2,i)

noncomputable def nxt (i : Fin m) : Fin m :=
  ⟨if i.val + 1 < m then i.val + 1 else 0, by split <;> omega⟩

noncomputable def prv (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m - 1 else i.val - 1, by split <;> omega⟩

theorem prv_nxt (i : Fin m) : prv (nxt i) = i := by
  apply Fin.ext
  simp only [prv, nxt]
  split_ifs <;> first | contradiction | omega

theorem nxt_prv (i : Fin m) : nxt (prv i) = i := by
  apply Fin.ext
  simp only [prv, nxt]
  split_ifs <;> omega

theorem nxt_ne (hm : 3 ≤ m) (i : Fin m) : nxt i ≠ i := by
  simp only [nxt, Ne, Fin.ext_iff]
  split <;> omega

theorem prv_ne (hm : 3 ≤ m) (i : Fin m) : prv i ≠ i := by
  simp only [prv, Ne, Fin.ext_iff]
  split <;> omega

theorem prv_ne_nxt (hm : 3 ≤ m) (i : Fin m) : prv i ≠ nxt i := by
  simp only [prv, nxt, Ne, Fin.ext_iff]
  split_ifs <;> omega

theorem nxt_nxt_ne (hm : 3 ≤ m) (i : Fin m) : nxt (nxt i) ≠ i := by
  intro eq
  apply prv_ne_nxt hm i
  exact (congrArg prv eq).symm.trans (prv_nxt _)

def E (a b : Vertex m) : Prop :=
  if a.1.val = 0 then b = x (prv a.2) ∨ b = x (nxt a.2) ∨ b = p (prv a.2) ∨ b = p a.2 ∨ b = r a.2
  else if a.1.val = 1 then b = x a.2 ∨ b = x (nxt a.2) ∨ b = r a.2
  else b = x a.2 ∨ b = p a.2

noncomputable instance decE : DecidableRel (@E m) := fun _ _ => by
  unfold E
  split_ifs <;> infer_instance

theorem at_x {i : Fin m} {v : Vertex m} :
    E (x i) v ↔ v = x (prv i) ∨ v = x (nxt i) ∨ v = p (prv i) ∨ v = p i ∨ v = r i := Iff.rfl

theorem at_p {i : Fin m} {v : Vertex m} :
    E (p i) v ↔ v = x i ∨ v = x (nxt i) ∨ v = r i := Iff.rfl

theorem at_r {i : Fin m} {v : Vertex m} :
    E (r i) v ↔ v = x i ∨ v = p i := Iff.rfl

theorem parts (v : Vertex m) : ∃ i, v = x i ∨ v = p i ∨ v = r i := by
  rcases v with ⟨k,i⟩
  refine ⟨i, ?_⟩
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem symmetric (a b : Vertex m) (h : E a b) : E b a := by
  obtain ⟨i, rfl | rfl | rfl⟩ := parts a
  · rcases at_x.mp h with rfl | rfl | rfl | rfl | rfl <;>
      simp only [at_x, at_p, at_r, nxt_prv, prv_nxt, true_or, or_true]
  · rcases at_p.mp h with rfl | rfl | rfl <;>
      simp only [at_x, at_r, prv_nxt, true_or, or_true]
  · rcases at_r.mp h with rfl | rfl <;> simp only [at_x, at_p, or_true]

theorem loopless (hm : 3 ≤ m) (a : Vertex m) : ¬ E a a := by
  obtain ⟨i, rfl | rfl | rfl⟩ := parts a
  · rw [at_x]
    simp [x, p, r, (prv_ne hm i).symm, (nxt_ne hm i).symm]
  · rw [at_p]
    simp [x, p, r]
  · rw [at_r]
    simp [x, p, r]

theorem size (m : ℕ) : (univ : Finset (Vertex m)).card = 3 * m := by
  simp [Vertex]

private theorem small {T : Finset (Vertex m)} (v a b : Vertex m)
    (neighbours : ∀ u ∈ T, E v u → u = a ∨ u = b) :
    (T.filter (E v)).card ≤ 2 := by
  have sub : T.filter (E v) ⊆ {a,b} := by
    intro u hu
    exact mem_insert.mpr ((neighbours u (mem_filter.mp hu).1 (mem_filter.mp hu).2).imp_right
      mem_singleton.mpr)
  apply (card_le_card sub).trans
  exact (card_insert_le _ _).trans (by simp)

theorem degeneracy (m : ℕ) : DegTwo (@E m) univ := by
  intro T _ ne
  by_cases hr : ∃ i, r i ∈ T
  · obtain ⟨i, hi⟩ := hr
    exact ⟨_, hi, small _ (x i) (p i) (fun _ _ h => at_r.mp h)⟩
  by_cases hp : ∃ i, p i ∈ T
  · obtain ⟨i, hi⟩ := hp
    refine ⟨_, hi, small _ (x i) (x (nxt i)) ?_⟩
    intro u hu h
    rcases at_p.mp h with e | e | rfl
    · exact Or.inl e
    · exact Or.inr e
    · exact (hr ⟨i, hu⟩).elim
  obtain ⟨v, hv⟩ := ne
  obtain ⟨i, rfl | rfl | rfl⟩ := parts v
  · refine ⟨_, hv, small _ (x (prv i)) (x (nxt i)) ?_⟩
    intro u hu h
    rcases at_x.mp h with e | e | rfl | rfl | rfl
    · exact Or.inl e
    · exact Or.inr e
    · exact (hp ⟨_, hu⟩).elim
    · exact (hp ⟨_, hu⟩).elim
    · exact (hr ⟨_, hu⟩).elim
  · exact (hp ⟨i, hv⟩).elim
  · exact (hr ⟨i, hv⟩).elim

/-- A nonempty set of indices closed under the cyclic successor is the full set. -/
theorem orbit (P : Fin m → Prop) (seed : ∃ i, P i) (step : ∀ i, P i → P (nxt i)) :
    ∀ i, P i := by
  classical
  obtain ⟨a, ha⟩ := seed
  let T := univ.filter P
  have ne : T.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  let i := T.max' ne
  have hn : P (nxt i) := step i (mem_filter.mp (T.max'_mem ne)).2
  have le : nxt i ≤ i := T.le_max' _ (mem_filter.mpr ⟨mem_univ _, hn⟩)
  have zero : (nxt i).val = 0 := by
    change (nxt i).val ≤ i.val at le
    simp only [nxt] at le ⊢
    split_ifs at * <;> omega
  have go : ∀ j (hj : j < m), P ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact (show nxt i = ⟨0, hj⟩ from Fin.ext zero) ▸ hn
    | succ j ih =>
      intro hj
      let k : Fin m := ⟨j, by omega⟩
      have eq : nxt k = ⟨j+1, hj⟩ := Fin.ext (if_pos hj)
      exact eq ▸ step k (ih k.isLt)
  exact fun j => go j.val j.isLt

theorem centre_circuit (hm : 3 ≤ m) {S : Finset (Vertex m)} (allX : ∀ i, x i ∈ S) :
    ∃ a, Circuit E S a m := by
  let t : ℕ → Fin m := fun j => ⟨if j < m then j else 0, by split <;> omega⟩
  have eq (i : ℕ) (hi : i < m) : (t i).val = i := if_pos hi
  refine ⟨fun j => x (t j), hm, ?_, ?_, ?_⟩
  · simp [t]
  · intro i hi j hj h
    have e : t i = t j := congrArg Prod.snd h
    exact (eq i (mem_range.mp hi)).symm.trans ((congrArg Fin.val e).trans (eq j (mem_range.mp hj)))
  · intro i hi
    refine ⟨allX _, at_x.mpr (Or.inr (Or.inl (congrArg x ?_)))⟩
    apply Fin.ext
    simp only [nxt, eq i hi]
    rfl

theorem centre_cycle (hm : 3 ≤ m) {S : Finset (Vertex m)} (allX : ∀ i, x i ∈ S) :
    HasCycle E S := ⟨m, centre_circuit hm allX⟩

private theorem leaves {L : Finset (Vertex m)} (free : ¬ ∃ a, Circuit E L a 3)
    {a b c : Vertex m} (ha : a ∈ L) (ab : E a b) (bc : E b c) (ca : E c a)
    (irr : ∀ a : Vertex m, ¬ E a a) : ∃ y, (y = b ∨ y = c) ∧ y ∉ L ∧ E a y := by
  by_cases hb : b ∈ L
  · by_cases hc : c ∈ L
    · exfalso
      have e1 : a ≠ b := fun e => irr b (e ▸ ab)
      have e2 : b ≠ c := fun e => irr c (e ▸ bc)
      have e3 : c ≠ a := fun e => irr a (e ▸ ca)
      let f : ℕ → Vertex m := fun j => if j % 3 = 0 then a else if j % 3 = 1 then b else c
      have one : ∀ i j : Fin 3, f i.val = f j.val → i.val = j.val := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [f, e1, e2, e3, e1.symm, e2.symm, e3.symm]
      have tour (i : Fin 3) : f i.val ∈ L ∧ E (f i.val) (f (i.val + 1)) := by
        fin_cases i
        · exact ⟨ha, ab⟩
        · exact ⟨hb, bc⟩
        · exact ⟨hc, ca⟩
      exact free ⟨f, le_rfl, rfl,
        fun i hi j hj => one ⟨i, mem_range.mp hi⟩ ⟨j, mem_range.mp hj⟩,
        fun i hi => tour ⟨i, hi⟩⟩
    exact ⟨c, Or.inr rfl, hc, symmetric _ _ ca⟩
  exact ⟨b, Or.inl rfl, hb, ab⟩

/-- Each of the triangles on the incoming arc and the private pair
requires a different right neighbour at a left centre. -/
theorem force_next_of_triangles (hm : 3 ≤ m) {L : Finset (Vertex m)}
    (free : ¬ ∃ a, Circuit E L a 3)
    (cross : ∀ z ∈ L, ∀ u ∈ univ \ L, ∀ v ∈ univ \ L, ∀ w ∈ univ \ L,
      E z u → E z v → E z w → u = v ∨ u = w ∨ v = w)
    (i : Fin m) (left : x i ∈ L) : x (nxt i) ∈ L := by
  obtain ⟨u, hu, ru, eu⟩ := leaves free left
    (show E (x i) (x (prv i)) from at_x.mpr (Or.inl rfl))
    (show E (x (prv i)) (p (prv i)) by simp only [at_x, true_or, or_true])
    (by simp only [at_p, nxt_prv, true_or, or_true]) (loopless hm)
  obtain ⟨v, hv, rv, ev⟩ := leaves free left
    (show E (x i) (p i) by simp only [at_x, true_or, or_true])
    (show E (p i) (r i) by simp only [at_p, or_true])
    (at_r.mpr (Or.inl rfl)) (loopless hm)
  by_contra out
  have right (z) (hz : z ∉ L) : z ∈ univ \ L := mem_sdiff.mpr ⟨mem_univ _, hz⟩
  have bad := cross _ left _ (right _ ru) _ (right _ rv) _ (right _ out)
    eu ev (at_x.mpr (Or.inr (Or.inl rfl)))
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [x, p, r, prv_ne_nxt hm i, prv_ne hm i] at bad

theorem force_next (hm : 3 ≤ m) {L : Finset (Vertex m)} (valid : Valid univ E L)
    (i : Fin m) (left : x i ∈ L) : x (nxt i) ∈ L :=
  force_next_of_triangles hm (fun h => valid.2.1 ⟨3,h⟩) valid.2.2.2 i left

theorem obstruction (hm : 3 ≤ m) : ¬ Split univ (@E m) := by
  rintro ⟨L, ok⟩
  by_cases seed : ∃ i, x i ∈ L
  · exact ok.2.1 (centre_cycle hm (orbit _ seed (force_next hm ok)))
  · exact ok.2.2.1 (centre_cycle hm (fun i => mem_sdiff.mpr
      ⟨mem_univ _, fun h => seed ⟨i,h⟩⟩))

/-! ## Every proper spanning subgraph is splittable -/

variable {H : Vertex m → Vertex m → Prop}

private theorem core {S : Finset (Vertex m)} (sym : ∀ a b, H a b → H b a)
    (cy : HasCycle H S) : ∃ T ⊆ S, T.Nonempty ∧
      ∀ v ∈ T, ∀ avoid, ∃ u ∈ T, H v u ∧ u ≠ avoid := by
  obtain ⟨n, f, hn, eq, inj, step⟩ := cy
  let a : Fin n → Vertex m := fun i => f i.val
  have adj (i : Fin n) : H (a i) (a (nxt i)) := by
    have t := (step i.val i.isLt).2
    simp only [a, nxt]
    split
    · exact t
    · rwa [show i.val + 1 = n by omega, eq] at t
  have one : Function.Injective a := fun i j e =>
    Fin.ext (inj (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) e)
  refine ⟨univ.image a, ?_, ⟨a ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact (step i.val i.isLt).1
  · intro y hy z
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    by_cases e : a (nxt i) = z
    · have t := adj (prv i)
      rw [nxt_prv] at t
      exact ⟨a (prv i), mem_image_of_mem _ (mem_univ _), sym _ _ t,
        fun g => prv_ne_nxt hn i (one (g.trans e.symm))⟩
    · exact ⟨a (nxt i), mem_image_of_mem _ (mem_univ _), adj _, e⟩

/-- First eliminate r, then p. A surviving cycle must traverse every
central vertex and every central edge. -/
theorem forest {S : Finset (Vertex m)} (sym : ∀ a b, H a b → H b a)
    (sub : ∀ a b, H a b → E a b)
    (cut : ∃ i, x i ∉ S ∨ ¬ H (x i) (x (nxt i)))
    (apart : ∀ i, x i ∈ S → p i ∈ S → x (nxt i) ∉ S)
    (broken : ∀ i, x i ∈ S → p i ∈ S → r i ∈ S →
      ¬ (H (x i) (p i) ∧ H (x i) (r i) ∧ H (p i) (r i))) : ¬ HasCycle H S := by
  intro cy
  obtain ⟨T, into, ne, two⟩ := core sym cy
  have nr (i) (hi : r i ∈ T) : False := by
    obtain ⟨u, hu, eu, nu⟩ := two _ hi (p i)
    obtain ⟨v, hv, ev, nv⟩ := two _ hi (x i)
    have ux : u = x i := (at_r.mp (sub _ _ eu)).resolve_right nu
    have vp : v = p i := (at_r.mp (sub _ _ ev)).resolve_left nv
    subst u v
    obtain ⟨w, hw, ew, nw⟩ := two _ hv (r i)
    rcases at_p.mp (sub _ _ ew) with rfl | rfl | e
    · exact broken i (into hu) (into hv) (into hi) ⟨sym _ _ ew, sym _ _ eu, sym _ _ ev⟩
    · exact apart i (into hu) (into hv) (into hw)
    · exact nw e
  have np (i) (hi : p i ∈ T) : False := by
    have pair (v) (hv : v ∈ T) (e : H (p i) v) : v = x i ∨ v = x (nxt i) := by
      rcases at_p.mp (sub _ _ e) with h | h | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact (nr i hv).elim
    obtain ⟨u, hu, eu, nu⟩ := two _ hi (x (nxt i))
    obtain ⟨v, hv, ev, nv⟩ := two _ hi (x i)
    have ux := (pair u hu eu).resolve_right nu
    have vy := (pair v hv ev).resolve_left nv
    subst u v
    exact apart i (into hu) (into hi) (into hv)
  have seed : ∃ i, x i ∈ T := by
    obtain ⟨v, hv⟩ := ne
    obtain ⟨i, rfl | rfl | rfl⟩ := parts v
    · exact ⟨i, hv⟩
    · exact (np i hv).elim
    · exact (nr i hv).elim
  have move (i) (hi : x i ∈ T) : x (nxt i) ∈ T ∧ H (x i) (x (nxt i)) := by
    obtain ⟨v, hv, ev, nv⟩ := two _ hi (x (prv i))
    rcases at_x.mp (sub _ _ ev) with e | rfl | rfl | rfl | rfl
    · exact (nv e).elim
    · exact ⟨hv, ev⟩
    · exact (np _ hv).elim
    · exact (np _ hv).elim
    · exact (nr _ hv).elim
  have allX := orbit _ seed (fun i hi => (move i hi).1)
  obtain ⟨i, missing⟩ := cut
  exact missing.elim (fun h => h (into (allX i))) (fun h => h (move i (allX i)).2)

private theorem sufficient (sym : ∀ a b, H a b → H b a)
    (sub : ∀ a b, H a b → E a b) (L : Finset (Vertex m))
    (allR : ∀ i, r i ∈ L) (either : ∀ i, x i ∉ L → p i ∈ L)
    (leftCut : ∃ i, x i ∉ L)
    (rightCut : ∃ i, x i ∈ L ∨ ¬ H (x i) (x (nxt i)))
    (apart : ∀ i, x i ∈ L → p i ∈ L → x (nxt i) ∉ L)
    (broken : ∀ i, x i ∈ L → p i ∈ L →
      ¬ (H (x i) (p i) ∧ H (x i) (r i) ∧ H (p i) (r i)))
    (cross : ∀ i, x i ∈ L → ∃ u v, ∀ y, y ∉ L → H (x i) y → y = u ∨ y = v) :
    Split univ H := by
  refine ⟨L, subset_univ _, forest sym sub ?_ apart (fun i hi hp _ => broken i hi hp),
    forest sym sub ?_ ?_ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := leftCut
    exact ⟨i, Or.inl hi⟩
  · obtain ⟨i, hi⟩ := rightCut
    exact ⟨i, hi.imp_left (fun a b => (mem_sdiff.mp b).2 a)⟩
  · exact fun i hi hp => ((mem_sdiff.mp hp).2 (either i (mem_sdiff.mp hi).2)).elim
  · exact fun i _ _ hr => ((mem_sdiff.mp hr).2 (allR i)).elim
  · intro z hz a ha b hb c hc ea eb ec
    have pair : ∃ u v, ∀ y, y ∉ L → H z y → y = u ∨ y = v := by
      obtain ⟨i, rfl | rfl | rfl⟩ := parts z
      · exact cross i hz
      · refine ⟨x i, x (nxt i), ?_⟩
        intro y hy e
        rcases at_p.mp (sub _ _ e) with h | h | rfl
        · exact Or.inl h
        · exact Or.inr h
        · exact (hy (allR i)).elim
      · exact ⟨x i, p i, fun _ _ e => at_r.mp (sub _ _ e)⟩
    obtain ⟨u, v, hit⟩ := pair
    rcases hit a (mem_sdiff.mp ha).2 ea with rfl | rfl <;>
      rcases hit b (mem_sdiff.mp hb).2 eb with rfl | rfl <;>
      rcases hit c (mem_sdiff.mp hc).2 ec with rfl | rfl <;>
      simp only [true_or, or_true]

/-- A missing central edge permits all central vertices on the right. -/
private theorem central (sym : ∀ a b, H a b → H b a)
    (sub : ∀ a b, H a b → E a b) (i : Fin m)
    (drop : ¬ H (x i) (x (nxt i))) : Split univ H := by
  let L := univ.filter (fun v : Vertex m => v.1 ≠ 0)
  have out (j : Fin m) : x j ∉ L := by simp [L, x]
  exact sufficient sym sub L (by simp [L, r]) (by simp [L, p])
    ⟨i, out i⟩ ⟨i, Or.inr drop⟩ (fun j h => (out j h).elim)
    (fun j h => (out j h).elim) (fun j h => (out j h).elim)

/-- A missing edge in the private triangle allows just its centre on the left. -/
private theorem privateEdge (hm : 3 ≤ m) (sym : ∀ a b, H a b → H b a)
    (sub : ∀ a b, H a b → E a b) (i : Fin m)
    (drop : ¬ (H (x i) (p i) ∧ H (x i) (r i) ∧ H (p i) (r i))) : Split univ H := by
  let L := univ.filter (fun v : Vertex m => v.1 ≠ 0 ∨ v.2 = i)
  have hx (j : Fin m) : x j ∈ L ↔ j = i := by simp [L, x]
  have hp (j : Fin m) : p j ∈ L := by simp [L, p]
  have hr (j : Fin m) : r j ∈ L := by simp [L, r]
  have out : x (nxt i) ∉ L := mt (hx _).mp (nxt_ne hm i)
  refine sufficient sym sub L hr (fun j _ => hp j) ⟨_,out⟩
    ⟨i, Or.inl ((hx _).mpr rfl)⟩ ?_ ?_ ?_
  · intro j h _
    obtain rfl := (hx j).mp h
    exact out
  · intro j h _
    obtain rfl := (hx j).mp h
    exact drop
  · intro j _
    refine ⟨x (prv j), x (nxt j), ?_⟩
    intro y hy e
    rcases at_x.mp (sub _ _ e) with h | h | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact (hy (hp _)).elim
    · exact (hy (hp _)).elim
    · exact (hy (hr _)).elim

/-- If the edge to the next centre is missing, put these two centres
on the left. Each p goes opposite its centre, and all r go left. -/
private theorem link (hm : 3 ≤ m) (sym : ∀ a b, H a b → H b a)
    (sub : ∀ a b, H a b → E a b) (i : Fin m)
    (drop : ¬ H (p i) (x (nxt i))) : Split univ H := by
  let L := univ.filter (fun v : Vertex m => v.1 = 2 ∨ (v.1 = 0 ↔ v.2 = i ∨ v.2 = nxt i))
  have hx (j : Fin m) : x j ∈ L ↔ j = i ∨ j = nxt i := by simp [L, x]
  have hp (j : Fin m) : p j ∈ L ↔ x j ∉ L := by simp [hx, L, p, x]
  have hr (j : Fin m) : r j ∈ L := by simp [L, r]
  have out : x (nxt (nxt i)) ∉ L := by rw [hx]; exact not_or.mpr ⟨nxt_nxt_ne hm i, nxt_ne hm _⟩
  have h0 : x i ∈ L := (hx _).mpr (Or.inl rfl)
  have h1 : x (nxt i) ∈ L := (hx _).mpr (Or.inr rfl)
  have prior : p (prv i) ∈ L :=
    (hp _).mpr (mt (hx _).mp (not_or.mpr ⟨prv_ne hm i, prv_ne_nxt hm i⟩))
  refine sufficient sym sub L hr (fun j => (hp j).mpr) ⟨_, out⟩ ⟨i, Or.inl h0⟩
    (fun j a b => ((hp j).mp b a).elim) (fun j a b => ((hp j).mp b a).elim) ?_
  intro j left
  rcases (hx j).mp left with rfl | eq
  · refine ⟨x (prv j), p j, ?_⟩
    intro y hy e
    rcases at_x.mp (sub _ _ e) with h | rfl | rfl | h | rfl
    · exact Or.inl h
    · exact (hy h1).elim
    · exact (hy prior).elim
    · exact Or.inr h
    · exact (hy (hr _)).elim
  · subst j
    refine ⟨x (nxt (nxt i)), p (nxt i), ?_⟩
    intro y hy e
    have edge := at_x.mp (sub _ _ e)
    rw [prv_nxt] at edge
    rcases edge with rfl | h | rfl | h | rfl
    · exact (hy h0).elim
    · exact Or.inl h
    · exact (drop (sym _ _ e)).elim
    · exact Or.inr h
    · exact (hy (hr _)).elim

/-- Any symmetric subrelation missing at least one edge has a split. -/
theorem edge_minimal (hm : 3 ≤ m) (sym : ∀ a b, H a b → H b a)
    (sub : ∀ a b, H a b → E a b) (missing : ∃ a b, E a b ∧ ¬ H a b) : Split univ H := by
  obtain ⟨a, b, e, drop⟩ := missing
  obtain ⟨i, rfl | rfl | rfl⟩ := parts a
  · rcases at_x.mp e with rfl | rfl | rfl | rfl | rfl
    · apply central sym sub (prv i)
      rw [nxt_prv]
      exact mt (sym _ _) drop
    · exact central sym sub i drop
    · apply link hm sym sub (prv i)
      rw [nxt_prv]
      exact mt (sym _ _) drop
    · exact privateEdge hm sym sub i (fun h => drop h.1)
    · exact privateEdge hm sym sub i (fun h => drop h.2.1)
  · rcases at_p.mp e with rfl | rfl | rfl
    · exact privateEdge hm sym sub i (fun h => drop (sym _ _ h.1))
    · exact link hm sym sub i drop
    · exact privateEdge hm sym sub i (fun h => drop h.2.2)
  · rcases at_r.mp e with rfl | rfl
    · exact privateEdge hm sym sub i (fun h => drop (sym _ _ h.2.1))
    · exact privateEdge hm sym sub i (fun h => drop (sym _ _ h.2.2))

/-- The central cycle witnesses the lower half of exact degeneracy two. -/
theorem exact_degeneracy (hm : 3 ≤ m) :
    DegTwo (@E m) univ ∧ ∃ T ⊆ (univ : Finset (Vertex m)),
      T.Nonempty ∧ ∀ v ∈ T, 2 ≤ (T.filter (E v)).card := by
  let T : Finset (Vertex m) := univ.image x
  have inside (i : Fin m) : x i ∈ T := mem_image_of_mem _ (mem_univ _)
  refine ⟨degeneracy _, T, subset_univ _, ⟨_, inside ⟨0, by omega⟩⟩, ?_⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  have pair : ({x (prv i), x (nxt i)} : Finset _) ⊆ T.filter (E (x i)) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | e
    · exact mem_filter.mpr ⟨inside _, at_x.mpr (Or.inl rfl)⟩
    · obtain rfl := mem_singleton.mp e
      exact mem_filter.mpr ⟨inside _, at_x.mpr (Or.inr (Or.inl rfl))⟩
  have count : ({x (prv i), x (nxt i)} : Finset _).card = 2 := by
    rw [card_insert_of_not_mem, card_singleton]
    exact fun e => prv_ne_nxt hm i (congrArg Prod.snd (mem_singleton.mp e))
  exact count.ge.trans (card_le_card pair)

/-- The initial member uses precisely the parent table of type B. -/
theorem three_matches_B : Matches univ (@E 3) B := by
  let code : Vertex 3 → V := fun v => ⟨3 * v.1.val + v.2.val, by omega⟩
  have inj : ∀ u v : Vertex 3, code u = code v → u = v := by
    intro u v h
    have eq := congrArg Fin.val h
    simp only [code] at eq
    apply Prod.ext <;> apply Fin.ext <;> omega
  refine ⟨code, fun u _ v _ => inj u v, ?_, ?_⟩
  · have surj : ∀ i, ∃ v, code v = i := by unfold code; decide
    intro i
    obtain ⟨v, eq⟩ := surj i
    exact ⟨v, mem_univ _, eq⟩
  · have graph : ∀ u v, E u v ↔ Adj B (code u) (code v) := by unfold code; decide
    exact fun u _ v _ => graph u v

/-- There is no finite order bound even for edge-minimal failures. -/
theorem unbounded (N : ℕ) : ∃ m : ℕ, 3 ≤ m ∧ N < (univ : Finset (Vertex m)).card ∧
    (∀ a b : Vertex m, E a b → E b a) ∧ (∀ a : Vertex m, ¬ E a a) ∧
    DegTwo (@E m) univ ∧ ¬ Split univ (@E m) ∧
    ∀ F : Vertex m → Vertex m → Prop, (∀ a b, F a b → F b a) →
      (∀ a b, F a b → E a b) → (∃ a b, E a b ∧ ¬ F a b) → Split univ F := by
  have hm : 3 ≤ N + 3 := by omega
  exact ⟨N+3, hm, by rw [size]; omega, symmetric, loopless hm, degeneracy _, obstruction hm,
    fun _ => edge_minimal hm⟩

end SplitNine.Rings
