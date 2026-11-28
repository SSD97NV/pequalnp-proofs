import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55999_not_aux.Search

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a rest
      omega

theorem live_separates (D : α → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b) (hun : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, hun a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      have hc' : (insert z rest).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hzrest]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hc'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a rest
      omega

theorem build_mono {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∀ j, k ≤ j → build bop uop goal j av := by
  intro j hj
  induction hj with
  | refl => exact h
  | step _ ih => exact Or.inl ih

end Live

section Lists

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : ℕ) (r : List ℕ) : List (List ℕ) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List ℕ} {a b : ℕ} {needed : Finset ℕ}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem recover_kept1 {ws r : List ℕ} {a : ℕ} {needed : Finset ℕ}
    (hp : ws.Perm (a :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a needed) :
    ∃ kept ∈ [r, a :: r], kept.Nodup ∧ kept.toFinset = needed := by
  have har := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a r.toFinset := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a := by
    intro v
    have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a needed := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons] at har
    grind
  by_cases ha : a ∈ needed
  · refine ⟨a :: r, by simp, har, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp, (List.nodup_cons.mp har).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List ℕ} {goal : ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_of_chunks {β : Type} (L : List β) (f : β → Bool) (B n : ℕ) (hlen : L.length ≤ B * n)
    (h : ∀ i < n, ((L.drop (B * i)).take B).all f = true) : L.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · subst h0; rw [Nat.zero_mul] at hlen; omega
    · exact h0
  have hi : j / B < n := by
    rw [Nat.div_lt_iff_lt_mul hB]; rw [Nat.mul_comm] at hlen; omega
  have hmod := Nat.mod_lt j hB
  have hdm := Nat.div_add_mod j B
  have hc := List.all_eq_true.mp (h (j / B) hi)
  apply hc
  rw [List.mem_iff_getElem]
  refine ⟨j % B, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1
    all_goals omega

end Lists

section Search

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero =>
      simp only [enc, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1
      simp only [enc]
      cases b <;> simp <;> omega

def maskN (N : ℕ) : ℕ := enc (List.replicate N true)

theorem maskN_testBit (N r : ℕ) : (maskN N).testBit r = decide (r < N) := by
  rw [maskN, testBit_enc]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : r < N <;> simp [h]

variable (goal mask : ℕ) (prs : List (ℕ × ℕ)) (N J : ℕ)

def prsOf : List (ℕ × ℕ) := (List.range J).map (fun j => (N + j, N + J + j))

def sepF (ws : List ℕ) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) ^^^ (w >>> (N + J)))) 0 &&& maskN J) == maskN J

def monF (ws : List ℕ) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) &&& (maskN J ^^^ (w >>> (N + J))))) 0 &&& maskN J)
    == maskN J

theorem foldr_or_testBit (f : ℕ → ℕ) (ws : List ℕ) (i : ℕ) :
    (ws.foldr (fun w acc => acc ||| f w) 0).testBit i = ws.any (fun w => (f w).testBit i) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons, Nat.testBit_or, ih, List.any_cons]
    exact Bool.or_comm _ _

def bop (a b : ℕ) : Finset ℕ := {a &&& b, a ||| b}
def uop (a : ℕ) : Finset ℕ := {mask ^^^ a}

def sepOK (ws : List ℕ) : Bool :=
  prs.all (fun pq => ws.any (fun w => w.testBit pq.1 != w.testBit pq.2))

def monOK (ws : List ℕ) : Bool :=
  prs.all (fun pq => ws.any (fun w => w.testBit pq.1 && !w.testBit pq.2))

theorem sepF_of {ws : List ℕ} (h : sepOK (prsOf N J) ws = true) : sepF N J ws = true := by
  simp only [sepOK, prsOf, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    List.any_eq_true, bne_iff_ne] at h
  simp only [sepF, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, maskN_testBit, foldr_or_testBit]
  by_cases hi : i < J
  · obtain ⟨w, hw, hd⟩ := h i hi
    simp only [hi, decide_true, Bool.and_true, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    revert hd
    cases w.testBit (N + i) <;> cases w.testBit (N + J + i) <;> simp
  · simp [hi]

theorem monF_of {ws : List ℕ} (h : monOK (prsOf N J) ws = true) : monF N J ws = true := by
  simp only [monOK, prsOf, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [monF, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, maskN_testBit, foldr_or_testBit]
  by_cases hi : i < J
  · obtain ⟨w, hw, hd1, hd2⟩ := h i hi
    simp only [hi, decide_true, Bool.and_true, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      maskN_testBit, hd1, hd2]
    simp [hi]
  · simp [hi]

variable (nt : Bool)

def uopN (a : ℕ) : Finset ℕ := if nt then {mask ^^^ a} else ∅

def chk (k : ℕ) (ws : List ℕ) : Bool :=
  decide (ws.length ≤ k + 2) && sepF N J ws && ((nt && ws.length != k + 2) || monF N J ws)

def LS : ℕ → List ℕ → Bool
  | 0, ws => ws == [goal]
  | k + 1, ws => ws == [goal] ||
      (chk N J nt k ws &&
        ((pairs ws).any (fun t => [t.1 &&& t.2.1, t.1 ||| t.2.1].any (fun z =>
            !ws.contains z && (keepChoices t.1 t.2.1 t.2.2).any (fun kept => LS k (z :: kept)))) ||
         (nt && (singles ws).any (fun t => !ws.contains (mask ^^^ t.1) &&
            [t.2, t.1 :: t.2].any (fun kept => LS k ((mask ^^^ t.1) :: kept))))))

theorem chk_mono {k : ℕ} {ws : List ℕ} (h : chk N J nt k ws = true) : chk N J nt (k + 1) ws = true := by
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨by omega, h2⟩, ?_⟩
  rcases h3 with ⟨hn, hl⟩ | h
  · exact Or.inl ⟨hn, by omega⟩
  · exact Or.inr h

theorem LS_mono : ∀ k ws, LS goal mask N J nt k ws = true → LS goal mask N J nt (k + 1) ws = true := by
  intro k
  induction k with
  | zero =>
    intro ws h
    simp only [LS] at h ⊢
    simp [h]
  | succ k ih =>
    intro ws h
    rw [LS] at h
    rw [LS]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨hc, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨chk_mono N J nt hc, ?_⟩
      rcases h with ⟨t, ht, z, hz, hc, kept, hk, hr⟩ | ⟨hnt, t, ht, hc, kept, hk, hr⟩
      · exact Or.inl ⟨t, ht, z, hz, hc, kept, hk, ih _ hr⟩
      · exact Or.inr ⟨hnt, t, ht, hc, kept, hk, ih _ hr⟩

theorem bop_comm (a b : ℕ) : bop a b = bop b a := by
  simp [bop, Nat.land_comm, Nat.lor_comm, Finset.pair_comm]

def Dpq (pq : ℕ × ℕ) (w : ℕ) : Prop := w.testBit pq.1 ≠ w.testBit pq.2

theorem bop_D (pq : ℕ × ℕ) (a b z : ℕ) (hz : z ∈ bop a b) (hdz : Dpq pq z) : Dpq pq a ∨ Dpq pq b := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  unfold Dpq at hdz ⊢
  rcases hz with rfl | rfl <;> revert hdz <;>
    simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit pq.1 <;> cases a.testBit pq.2 <;>
    cases b.testBit pq.1 <;> cases b.testBit pq.2 <;> simp

theorem bop_O (pq : ℕ × ℕ) (a b z : ℕ) (hz : z ∈ bop a b)
    (hdz : z.testBit pq.1 = true ∧ z.testBit pq.2 = false) :
    (a.testBit pq.1 = true ∧ a.testBit pq.2 = false) ∨
      (b.testBit pq.1 = true ∧ b.testBit pq.2 = false) := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> revert hdz <;>
    simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit pq.1 <;> cases a.testBit pq.2 <;>
    cases b.testBit pq.1 <;> cases b.testBit pq.2 <;> simp

theorem sep_of_live (hD : ∀ pq ∈ prs, Dpq pq goal)
    (hM : ∀ pq ∈ prs, mask.testBit pq.1 = mask.testBit pq.2)
    {k : ℕ} {ws : List ℕ} (h : live bop (uopN mask nt) goal k ws.toFinset) :
    sepOK prs ws = true := by
  simp only [sepOK, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro pq hpq
  obtain ⟨w, hw, hd⟩ := live_separates (Dpq pq) (hD pq hpq) (bop_D pq)
    (by
      intro a z hz hdz
      unfold uopN at hz
      split at hz
      · simp only [Finset.mem_singleton] at hz
        subst hz
        unfold Dpq at hdz ⊢
        have hm := hM pq hpq
        revert hdz
        simp only [Nat.testBit_xor, hm]
        cases mask.testBit pq.2 <;> cases a.testBit pq.1 <;> cases a.testBit pq.2 <;> simp
      · simp at hz) h
  exact ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem mon_of_live (hO : ∀ pq ∈ prs, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false)
    {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bop (uopN mask nt) goal k ws.toFinset)
    (hc : nt = false ∨ ws.length = k + 1) : monOK prs ws = true := by
  simp only [monOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  intro pq hpq
  rcases hc with hnt | hc
  · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit pq.1 = true ∧ w.testBit pq.2 = false)
      (hO pq hpq) (bop_O pq) (by intro a z hz; simp [uopN, hnt] at hz) h
    exact ⟨w, List.mem_toFinset.mp hw, hd⟩
  · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit pq.1 = true ∧ w.testBit pq.2 = false)
      (hO pq hpq) (bop_O pq) h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem chk_of_live (hD : ∀ pq ∈ prsOf N J, Dpq pq goal)
    (hM : ∀ pq ∈ prsOf N J, mask.testBit pq.1 = mask.testBit pq.2)
    (hO : ∀ pq ∈ prsOf N J, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false)
    {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bop (uopN mask nt) goal (k + 1) ws.toFinset) : chk N J nt k ws = true := by
  have hcard := live_card h
  rw [List.toFinset_card_of_nodup hn] at hcard
  have hsep := sepF_of N J (sep_of_live goal mask (prsOf N J) nt hD hM h)
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨⟨hcard, hsep⟩, ?_⟩
  by_cases hnt : nt = true
  · by_cases hl : ws.length = k + 2
    · exact Or.inr (monF_of N J (mon_of_live goal mask (prsOf N J) nt hO hn h (Or.inr hl)))
    · exact Or.inl ⟨hnt, hl⟩
  · exact Or.inr (monF_of N J (mon_of_live goal mask (prsOf N J) nt hO hn h
      (Or.inl (by simpa using hnt))))

theorem LS_complete (hD : ∀ pq ∈ prsOf N J, Dpq pq goal)
    (hM : ∀ pq ∈ prsOf N J, mask.testBit pq.1 = mask.testBit pq.2)
    (hO : ∀ pq ∈ prsOf N J, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false) :
    ∀ k (ws : List ℕ), ws.Nodup → live bop (uopN mask nt) goal k ws.toFinset →
      LS goal mask N J nt k ws = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    simp [LS, singleton_list hn h]
  | succ k ih =>
    intro ws hn h
    have hchk := chk_of_live goal mask N J nt hD hM hO hn h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩ |
        ⟨a, ha, z, hz, hout, needed, hs, tail⟩
    · exact LS_mono goal mask N J nt k ws (ih ws hn skip)
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have hzc : ws.contains z = false := by
        simpa using fun hh => hout (List.mem_toFinset.mpr hh)
      have go {a b : ℕ} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ bop a b) :
          [a &&& b, a ||| b].any (fun z =>
            !ws.contains z && (keepChoices a b r).any (fun kept => LS goal mask N J nt k (z :: kept)))
            = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live bop (uopN mask nt) goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hrec := ih _ hnd hl
        simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨z, ?_, hzc, kept, hk, hrec⟩
        simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hop
        rcases hop with rfl | rfl <;> simp
      simp only [LS, Bool.or_eq_true, Bool.and_eq_true]
      right
      refine ⟨hchk, Or.inl ?_⟩
      simp only [List.any_eq_true]
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, by simpa using go hp hs hz⟩
      · exact ⟨(b, a, r), swap, by
          simpa using go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
            (bop_comm a b ▸ hz)⟩
    · obtain ⟨r, hm, hp⟩ := pick_one (List.mem_toFinset.mp ha)
      by_cases hnt : nt = true
      · simp only [uopN, hnt, if_true, Finset.mem_singleton] at hz
        subst hz
        have hzc : ws.contains (mask ^^^ a) = false := by
          simpa using fun hh => hout (List.mem_toFinset.mpr hh)
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept1 hp hn hs
        have hznew : (mask ^^^ a) ∉ kept := by
          intro hu
          apply hout
          rw [hs]
          exact Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu))
        have hnd : ((mask ^^^ a) :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live bop (uopN mask nt) goal k ((mask ^^^ a) :: kept).toFinset := by
          simpa [hfin] using tail
        have hrec := ih _ hnd hl
        simp only [LS, Bool.or_eq_true, Bool.and_eq_true]
        right
        refine ⟨hchk, Or.inr ⟨hnt, ?_⟩⟩
        simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨(a, r), hm, hzc, kept, hk, hrec⟩
      · simp [uopN, hnt] at hz

def kidsN (ws : List ℕ) : List (List ℕ) :=
  (pairs ws).flatMap (fun t => [t.1 &&& t.2.1, t.1 ||| t.2.1].flatMap (fun z =>
      if ws.contains z then [] else (keepChoices t.1 t.2.1 t.2.2).map (fun kept => z :: kept))) ++
  (if nt then (singles ws).flatMap (fun t =>
      if ws.contains (mask ^^^ t.1) then [] else
        [t.2, t.1 :: t.2].map (fun kept => (mask ^^^ t.1) :: kept)) else [])

def expand (k : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap (fun ws => if chk N J nt k ws then kidsN mask nt ws else [])

theorem LS_split {k : ℕ} {ws : List ℕ} (h : LS goal mask N J nt (k + 1) ws = true) :
    ws = [goal] ∨ ∃ c ∈ kidsN mask nt ws, chk N J nt k ws = true ∧ LS goal mask N J nt k c = true := by
  rw [LS] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  rcases h with h | ⟨hc, ⟨t, ht, z, hz, hzc, kept, hk, hr⟩ | ⟨hnt, t, ht, hzc, kept, hk, hr⟩⟩
  · exact Or.inl h
  · right
    refine ⟨z :: kept, ?_, hc, hr⟩
    unfold kidsN
    apply List.mem_append_left
    rw [List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨z, hz, ?_⟩
    rw [hzc]
    exact List.mem_map.mpr ⟨kept, hk, rfl⟩
  · right
    refine ⟨(mask ^^^ t.1) :: kept, ?_, hc, hr⟩
    unfold kidsN
    apply List.mem_append_right
    rw [hnt, if_pos rfl, List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    rw [hzc]
    exact List.mem_map.mpr ⟨kept, hk, rfl⟩

theorem split_all (k : ℕ) (L : List (List ℕ)) (h1 : L.all (fun ws => !(ws == [goal])) = true)
    (h2 : (expand mask N J nt k L).all (fun c => !LS goal mask N J nt k c) = true) :
    L.all (fun ws => !LS goal mask N J nt (k + 1) ws) = true := by
  rw [List.all_eq_true]
  intro ws hws
  cases e : LS goal mask N J nt (k + 1) ws
  · rfl
  · exfalso
    rcases LS_split goal mask N J nt e with hg | ⟨c, hc, hck, hl⟩
    · have := List.all_eq_true.mp h1 ws hws
      simp [hg] at this
    · have hmem : c ∈ expand mask N J nt k L := by
        unfold expand
        rw [List.mem_flatMap]
        exact ⟨ws, hws, by rw [hck, if_pos rfl]; exact hc⟩
      have := List.all_eq_true.mp h2 c hmem
      simp [hl] at this

end Search

end PEqualNP.Outside.L_meta_55999_not_aux.Search

namespace PEqualNP.Outside.L_meta_55999_not_aux.Search
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

section Circ

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) :
    W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] =
      if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h, List.getElem?_eq_getElem h]
  · simp [h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]
    rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · have h2 : (W.getD r []).length ≤ i := by rw [hl _ (row_of_lt h)]; exact hi
    exact List.getD_eq_default _ _ h2
  · rw [row_of_ge (Nat.le_of_not_lt h)]
    rfl

def okGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L N : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = N) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < N → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (N ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have hm := row_of_lt h
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ hm] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]
    rw [(hz r).2 (by omega)]
    rfl

theorem gate_step {W : List (List Bool)} {L N : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = N) (av : Finset ℕ) (hmask : maskN N ∈ av) (hinv : ∀ i, beh W i ∈ av)
    (g : Gate) (hg : okGate g) :
    ∃ z, (z ∈ av ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bop a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uop (maskN N) a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hbeyond := beh_beyond hl (le_refl L)
  have hi : ∀ i r, N ≤ r → (beh W i).testBit r = false := by
    intro i r hr
    rw [beh_testBit, row_of_ge (by omega)]
    rfl
  have hmk : ∀ r, N ≤ r → (maskN N).testBit r = false := by
    intro r hr
    rw [maskN_testBit]
    simp; omega
  have hmk' : ∀ r, r < N → (maskN N).testBit r = true := by
    intro r hr
    rw [maskN_testBit]
    simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨maskN N, Or.inl hmask, beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], fun hr => hmk r hr⟩
    · refine ⟨0, Or.inl (hbeyond ▸ hinv L), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨maskN N, Or.inl hmask, beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], fun hr => hmk r hr⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => hi i r hr⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => hi i r hr⟩
    · refine ⟨maskN N ^^^ beh W i, Or.inr (Or.inr ⟨rfl, beh W i, hinv i, by simp [uop]⟩),
        beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases e : beh W i = beh W j
        · left; rw [e, Nat.and_self]; exact hinv j
        · right; left; exact ⟨_, hinv i, _, hinv j, e, by simp [bop]⟩
      · intro r
        exact ⟨fun _ => by simp [Nat.testBit_and, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_and, hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases e : beh W i = beh W j
        · left; rw [e, Nat.or_self]; exact hinv j
        · right; left; exact ⟨_, hinv i, _, hinv j, e, by simp [bop]⟩
      · intro r
        exact ⟨fun _ => by simp [Nat.testBit_or, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_or, hi i r hr, hi j r hr]⟩
    · refine ⟨maskN N ^^^ beh W i, Or.inr (Or.inr ⟨rfl, beh W i, hinv i, by simp [uop]⟩),
        beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih =>
    intro W
    show stepAll gs (W.map (fun w => step w g)) = _
    rw [ih, List.map_map]
    rfl

def okN (nt : Bool) (g : Gate) : Prop := okGate g ∧ (nt = false → g.op ≠ GateOp.not)

theorem to_buildN (nt : Bool) (N goal : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, okN nt g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = N →
      maskN N ∈ av → (∀ i, beh W i ∈ av) → ∀ o, beh (stepAll gs W) o = goal →
      build bop (uopN (maskN N) nt) goal gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ _ hinv o ho
    exact ho ▸ hinv o
  | cons g gs ih =>
    intro L W av hl hN hm hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_step hl hN av hm hinv g (hg g (by simp)).1
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = N := by simp [hN]
    have hinv' : ∀ i, beh (W.map (fun w => step w g)) i ∈ insert z av := by
      intro i
      by_cases hi : i = L
      · subst hi; rw [hbz]; exact Finset.mem_insert_self _ _
      · rw [beh_old hl g hi]; exact Finset.mem_insert_of_mem (hinv i)
    have hrec := ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av)
      hl' hN' (Finset.mem_insert_of_mem hm) hinv' o ho
    rw [List.length_cons]
    rcases hz with hz | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hop, a, ha, hz⟩
    · rw [Finset.insert_eq_of_mem hz] at hrec; exact Or.inl hrec
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hrec⟩)
    · by_cases hnt : nt = true
      · refine Or.inr (Or.inr ⟨a, ha, z, ?_, hrec⟩)
        simp only [uop, Finset.mem_singleton] at hz
        simp [uopN, hnt, hz]
      · exact absurd hop ((hg g (by simp)).2 (by simpa using hnt))

end Circ
end PEqualNP.Outside.L_meta_55999_not_aux.Search

namespace PEqualNP.Outside.L_meta_55999_not_aux
namespace Rename
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_snoc_eq {α : Type} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

end Rename

namespace Restriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def isNotOp (g : Gate) : Bool := match g.op with | .not => true | _ => false
lemma isNotOp_eq_true (g : Gate) : isNotOp g = true ↔ g.op = GateOp.not := by
  cases g with | mk op ins => cases op <;> simp [isNotOp]
lemma countP_not_le_one (gs : List Gate)
    (huniq : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    gs.countP isNotOp ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hgn : g.op = GateOp.not
    · have hrest : gs.countP isNotOp = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hx
        intro hxn
        have heq := huniq ⟨0, by simp⟩ ⟨idx.val + 1, by simp [idx.isLt]⟩ hgn ((isNotOp_eq_true _).1 hxn)
        simp at heq
      simp [(isNotOp_eq_true g).2 hgn, hrest]
    · have hle := ih (fun i j hi hj => by
        have heq := huniq ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩ hi hj
        exact Fin.ext (by simpa using congrArg Fin.val heq))
      have hgnf : isNotOp g = false := Bool.eq_false_iff.2 fun h => hgn ((isNotOp_eq_true g).1 h)
      simp [hgnf, hle]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, Stat.Valid w.length s) :
    Stat.Valid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    Stat.val (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show Stat.Valid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, Stat.Valid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

theorem elim_snoc (n : ℕ) (A : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ [g]) acc = elimStep n (elim n A acc) g := by
  simp [elim, List.foldl_append]

theorem elim_stats_length (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]
    simp [elimStep]
    omega

theorem inv_start {n n' : ℕ} (s0 : Fin n → Stat) (hv : ∀ i, Stat.Valid n' (s0 i))
    (y : Fin n' → Bool) :
    Inv n' (List.ofFn y) (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) (List.ofFn s0, []) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hlt : i < n
  · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
      getD_ofFn n s0 _ ⟨i, hlt⟩
    have h2 : (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)).getD i false
        = Stat.val (List.ofFn y) (s0 ⟨i, hlt⟩) :=
      getD_ofFn n (fun i => Stat.val (List.ofFn y) (s0 i)) _ ⟨i, hlt⟩
    show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [h1, h2]
    exact ⟨by simpa using hv ⟨i, hlt⟩, rfl⟩
  · show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem restrict_sem {n n' : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) :
    CleanL n' (elim n' gs (List.ofFn s0, [])).2 ∧
    ∀ (y : Fin n' → Bool) (o : ℕ),
      Stat.val (wiresFrom (elim n' gs (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' gs (List.ofFn s0, [])).1.getD o (Sum.inl false)) =
      (wiresFrom gs (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i))).getD o false := by
  constructor
  · exact clean_elim n' (List.ofFn fun _ : Fin n' => false) (by simp) gs _ _ hok
      (inv_start s0 hv _) (by intro p g hp; simp at hp)
  · intro y o
    exact ((inv_elim n' (List.ofFn y) (by simp) gs _ _ hok (inv_start s0 hv y)).2 o).2

theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

theorem elim_count_marked (n : ℕ) (A B : List Gate) (g : Gate) (acc : List Stat × List Gate)
    (hg : isNotGate g.op = false)
    (hnone : (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1 = none) :
    nonNotCount (elim n (A ++ g :: B) acc).2 + 1 ≤ nonNotCount acc.2 + nonNotCount (A ++ g :: B) := by
  have h1 : elim n (A ++ g :: B) acc = elim n B (elimStep n (elim n A acc) g) := by
    simp [elim, List.foldl_append]
  have h2 := elim_nonNotCount n B (elimStep n (elim n A acc) g)
  have h3 := elim_nonNotCount n A acc
  have h4 : nonNotCount (elimStep n (elim n A acc) g).2 = nonNotCount (elim n A acc).2 := by
    show nonNotCount ((elim n A acc).2 ++ (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1.toList) = _
    rw [hnone]
    simp
  have h5 : nonNotCount (A ++ g :: B) = nonNotCount A + nonNotCount B + 1 := by
    simp [nonNotCount, List.countP_append, List.countP_cons, hg]
    omega
  rw [h1, h5]
  omega

theorem simplify_binary_some (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (m : ℕ)
    (ins : List Stat) (h : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at h ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at h ⊢

theorem simplify_not_inr (m : ℕ) (ins : List Stat) (k : ℕ)
    (h : (simplify GateOp.not m ins).2 = Sum.inr k) : ∃ a rest, ins = Sum.inr a :: rest := by
  rcases ins with _ | ⟨a, l⟩
  · simp [simplify, simpNot] at h
  · cases a with
    | inl c => simp [simplify, simpNot] at h
    | inr a => exact ⟨a, l, rfl⟩

theorem restrict_drop {n : ℕ} (C : Circuit) (hfan : FanInTwo C) (p : Fin n)
    (f : (Fin n → Bool) → Bool) (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x p false) ≠ f (Function.update y p false)) :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates + 1 ≤ nonNotCount C.gates ∧
      ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f (Function.update x p false) := by
  classical
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  let s0 : Fin n → Stat := fun i => if i = p then Sum.inl false else Sum.inr i.val
  have s0p : ∀ i : Fin n, i = p → s0 i = Sum.inl false := fun i h => if_pos h
  have s0n : ∀ i : Fin n, i ≠ p → s0 i = Sum.inr i.val := fun i h => if_neg h
  have hv : ∀ i, Stat.Valid n (s0 i) := by
    intro i
    by_cases h : i = p
    · rw [s0p i h]; trivial
    · rw [s0n i h]; exact i.isLt
  have hold : ∀ y : Fin n → Bool,
      (fun i => Stat.val (List.ofFn y) (s0 i)) = Function.update y p false := by
    intro y
    funext i
    by_cases h : i = p
    · rw [s0p i h, h, Function.update_self]; rfl
    · rw [s0n i h, Function.update_of_ne h]
      exact getD_ofFn n y false i
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n → Bool,
      Stat.val (wiresFrom (elim n C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false))
        = f (Function.update y p false) := by
    intro y
    rw [hsem y C.output, hold y, ← he]
    rfl
  cases hst : (elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr jo =>
    refine ⟨⟨(elim n C.gates (List.ofFn s0, [])).2, jo⟩, clean_fan n _ jo hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n C.gates (List.ofFn s0, [])
    swap
    · intro y
      have h := hval y
      rw [hst] at h
      exact h
    · by_cases hstrict : ∃ A g B, C.gates = A ++ g :: B ∧ isNotGate g.op = false ∧
          (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
            (g.inputs.map fun i => (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).1
              = none
      · obtain ⟨A, g, B, hsplit, hg, hnone⟩ := hstrict
        have hc := elim_count_marked n A B g (List.ofFn s0, []) hg hnone
        rw [← hsplit] at hc
        have hz : nonNotCount (([] : List Gate)) = 0 := rfl
        show nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1 ≤ nonNotCount C.gates
        have hc' : nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1
            ≤ nonNotCount ([] : List Gate) + nonNotCount C.gates := hc
        omega
      · exfalso
        push_neg at hstrict
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have key : ∀ A B, C.gates = A ++ B → ∀ i k,
            (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false) = Sum.inr k →
            (wiresFrom A (List.ofFn (Function.update x p true))).getD i false
              = (wiresFrom A (List.ofFn (Function.update x p false))).getD i false := by
          intro A
          induction A using List.reverseRecOn with
          | nil =>
            intro B _ i k hik
            have hik0 : (List.ofFn s0).getD i (Sum.inl false) = Sum.inr k := hik
            show (List.ofFn (Function.update x p true)).getD i false
              = (List.ofFn (Function.update x p false)).getD i false
            by_cases hlt : i < n
            · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
                getD_ofFn n s0 _ ⟨i, hlt⟩
              have hne : (⟨i, hlt⟩ : Fin n) ≠ p := by
                intro h
                rw [h1, s0p _ h] at hik0
                cases hik0
              have e1 : (List.ofFn (Function.update x p true)).getD i false
                  = Function.update x p true ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              have e2 : (List.ofFn (Function.update x p false)).getD i false
                  = Function.update x p false ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
            · exfalso
              rw [List.getD_eq_default _ _ (by simp; omega)] at hik0
              cases hik0
          | append_singleton A g ih =>
            intro B hsplit i k hik
            have hsplit' : C.gates = A ++ g :: B := by rw [hsplit]; simp
            have ihA := ih (g :: B) hsplit'
            have hgok : Ok g := hok g (by rw [hsplit']; simp)
            have hlen : (elim n A (List.ofFn s0, [])).1.length = n + A.length := by
              rw [elim_stats_length]; simp
            have hw : ∀ X : List Bool, wiresFrom (A ++ [g]) X = wiresFrom A X ++
                [g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false)] := by
              intro X; rw [wiresFrom_append]; rfl
            have hwl : ∀ X : List Bool, X.length = n →
                (wiresFrom A X).length = n + A.length := by
              intro X hX; rw [length_wiresFrom, hX]
            rw [elim_snoc] at hik
            have hik1 : ((elim n A (List.ofFn s0, [])).1 ++
                [(simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2]).getD i
                  (Sum.inl false) = Sum.inr k := hik
            rw [hw, hw]
            by_cases hi : i = n + A.length
            · have hik2 : (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2 = Sum.inr k := by
                rw [hi, ← hlen, getD_snoc_eq] at hik1
                exact hik1
              have e1 : ∀ X : List Bool, X.length = n →
                  (wiresFrom A X ++ [g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A X).getD i false)]).getD i false
                  = g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false) := by
                intro X hX
                rw [hi, ← hwl X hX, getD_snoc_eq]
              rw [e1 _ (by simp), e1 _ (by simp)]
              have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hgok.1
              have binary : (g.op = GateOp.and ∨ g.op = GateOp.or) →
                  g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p true))).getD i false)
                  = g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p false))).getD i false) := by
                intro hb
                have hnn : isNotGate g.op = false := by
                  rcases hb with h | h <;> rw [h] <;> rfl
                have hemit := hstrict A g B hsplit' hnn
                obtain ⟨a, b, hins⟩ := simplify_binary_some g.op hb _ _ hemit
                rcases hgi : g.inputs with _ | ⟨u, _ | ⟨v, _ | ⟨c, l⟩⟩⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hins
                  have hu := ihA u a hins.1
                  have hv' := ihA v b hins.2
                  simp only [List.map_cons, List.map_nil, hu, hv']
                · rw [hgi] at hins; simp at hins
              rcases hop with hop | hop | hop
              · exact binary (Or.inl hop)
              · exact binary (Or.inr hop)
              · rw [hop] at hik2
                obtain ⟨a, rest, hins⟩ := simplify_not_inr _ _ _ hik2
                rcases hgi : g.inputs with _ | ⟨u, l⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.cons.injEq] at hins
                  have hu := ihA u a hins.1
                  rw [hop]
                  simp only [GateOp.eval, List.map_cons, List.headD_cons, hu]
            · rw [getD_snoc_ne _ _ _ _ (by rw [hlen]; exact hi)] at hik1
              rw [getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi),
                getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi)]
              exact ihA i k hik1
        have hfin := key C.gates [] (by simp) C.output jo hst
        rw [← he, ← he]
        exact hfin

end Restrict
end Restriction
end PEqualNP.Outside.L_meta_55999_not_aux

namespace PEqualNP.Outside.L_meta_55999_not_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Restriction.CircuitProof

def pulse {n : ℕ} (i j k : Fin n) : Bool := decide (k = i ∨ k = j)

def selector : Fin 6 → Fin 5 := Fin.cases 0 id

theorem counted (gs : List Gate) : opCount isNotGate gs + nonNotCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [opCount, nonNotCount, List.countP_cons, List.length_cons] at *
    cases isNotGate g.op <;> simp_all <;> omega

theorem dropVertexZero
    (h : ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6,
      C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (270682279 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :
    ∃ D : Circuit, FanInTwo D ∧ D.size ≤ 10 ∧ ∀ i j : Fin 5,
      D.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) =
        (266833 : ℕ).testBit (5 * min i.val j.val + max i.val j.val) := by
  obtain ⟨C, hc, hs, ht⟩ := h
  let f := fun x : Fin 6 → Bool => C.eval (List.ofFn x)
  have ht' (i j : Fin 6) : f (pulse i j) =
      (270682279 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := ht i j
  have a : Function.update (pulse (5 : Fin 6) 5) 0 true = pulse 0 5 := by decide +kernel
  have b : Function.update (pulse (5 : Fin 6) 5) 0 false = pulse 5 5 := by decide +kernel
  have c : Function.update (pulse (1 : Fin 6) 1) 0 false = pulse 1 1 := by decide +kernel
  have essential : ∃ x, f (Function.update x 0 true) ≠ f (Function.update x 0 false) := by
    refine ⟨pulse 5 5, ?_⟩
    rw [a, b, ht', ht']
    decide
  have nonconstant : ∃ x y, f (Function.update x 0 false) ≠ f (Function.update y 0 false) := by
    refine ⟨pulse 1 1, pulse 5 5, ?_⟩
    rw [c, b, ht', ht']
    decide
  obtain ⟨D, hd, hn, ho, he⟩ := Restriction.Restrict.restrict_drop C hc 0 f
    (fun _ => rfl) essential nonconstant
  have szD : D.gates.length ≤ 10 := by
    change C.gates.length ≤ 11 at hs
    have x := counted C.gates
    have y := counted D.gates
    omega
  refine ⟨Rename.relabel 6 5 selector D, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ D.gates.map (Rename.relGate 6 5 selector) at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact ⟨(hd g' hg').1, by simpa [Rename.relGate] using (hd g' hg').2⟩
  · simpa [Circuit.size, Rename.relabel] using szD
  · have hinput : ∀ i j : Fin 5,
        Function.update (pulse i j ∘ selector) (0 : Fin 6) false = pulse i.succ j.succ := by
      decide +kernel
    have hbits : ∀ i j : Fin 5,
        (270682279 : ℕ).testBit (6 * min i.succ.val j.succ.val + max i.succ.val j.succ.val) =
        (266833 : ℕ).testBit (5 * min i.val j.val + max i.val j.val) := by decide +kernel
    intro i j
    have ren := (Rename.rel_fold 6 5 selector D.gates _ _ (Rename.rel_init 6 5 selector (pulse i j))).2.2 D.output
    calc
      _ = D.eval (List.ofFn (pulse i j ∘ selector)) := ren
      _ = f (Function.update (pulse i j ∘ selector) 0 false) := he _
      _ = f (pulse i.succ j.succ) := congrArg f (hinput i j)
      _ = _ := (ht' _ _).trans (hbits i j)

end PEqualNP.Outside.L_meta_55999_not_aux

namespace PEqualNP.Outside.L_meta_55999_not_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_55999_not_aux.Search

def rawFive : Finset ℕ := {31, 482, 3652, 13448, 26896, 0, 32767}

def fivePairs : List (Fin 5 × Fin 5) :=
  [(0,0), (0,1), (0,2), (0,3), (0,4), (1,1), (1,2), (1,3), (1,4),
    (2,2), (2,3), (2,4), (3,3), (3,4), (4,4)]

def fiveRow (p : Fin 5 × Fin 5) : List Bool :=
  List.ofFn fun i : Fin 5 => decide (i = p.1 ∨ i = p.2)

def fiveOut (p : Fin 5 × Fin 5) : Bool :=
  (266833 : ℕ).testBit (5 * min p.1.val p.2.val + max p.1.val p.2.val)

theorem fiveToBuild
    (h : ∃ D : Circuit, FanInTwo D ∧ D.size ≤ 10 ∧ ∀ i j : Fin 5,
      D.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) =
        (266833 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) :
    build bop (uop 32767) 4913 10 rawFive := by
  obtain ⟨D, hd, hs, ht⟩ := h
  let X := fivePairs.map fiveRow
  have hX : ∀ w ∈ X, w.length = 5 := by
    intro w hw
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    simp [fiveRow]
  have hinp : ∀ i : Fin 5, beh X i.val ∈ rawFive := by decide +kernel
  have hv : ∀ i : ℕ, beh X i ∈ rawFive := by
    intro i
    by_cases hi : i < 5
    · exact hinp ⟨i,hi⟩
    · rw [beh_beyond hX (Nat.le_of_not_lt hi)]
      decide +kernel
  have hval : X.map (fun x => D.eval x) = fivePairs.map fiveOut := by
    rw [show X = fivePairs.map fiveRow by rfl, List.map_map]
    exact List.map_congr_left (fun p _ => ht p.1 p.2)
  have hn : enc (fivePairs.map fiveOut) = 4913 := by decide +kernel
  have hfin : beh (stepAll D.gates X) D.output = 4913 := by
    rw [← hn, ← hval, beh, stepAll_eq, List.map_map]
    rfl
  have hh := to_buildN true 15 4913 D.gates (fun g hg => ⟨hd g hg, by simp⟩)
    5 X rawFive hX (by decide +kernel) (by decide +kernel) hv D.output hfin
  exact build_mono hh 10 hs

end PEqualNP.Outside.L_meta_55999_not_aux

namespace PEqualNP.Outside.L_meta_55999_not_aux.Four
open PEqualNP.Outside.L_meta_55999_not_aux.Search

def pack (ix : List ℕ) (x : ℕ) : ℕ := enc (ix.map (fun i => x.testBit i))

theorem bits_pack (ix : List ℕ) (x j : ℕ) :
    (pack ix x).testBit j = ((ix[j]?).map (fun i => x.testBit i)).getD false := by
  simp [pack, testBit_enc, List.getD_eq_getElem?_getD, List.getElem?_map]

theorem pack_and (ix : List ℕ) (x y : ℕ) : pack ix (x &&& y) = pack ix x &&& pack ix y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, bits_pack]
  cases ix[j]? <;> simp [Nat.testBit_and]

theorem pack_or (ix : List ℕ) (x y : ℕ) : pack ix (x ||| y) = pack ix x ||| pack ix y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or, bits_pack]
  cases ix[j]? <;> simp [Nat.testBit_or]

theorem pack_xor (ix : List ℕ) (x y : ℕ) : pack ix (x ^^^ y) = pack ix x ^^^ pack ix y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, bits_pack]
  cases ix[j]? <;> simp [Nat.testBit_xor]

theorem liftBuild (f : ℕ → ℕ) (ha : ∀ a b, f (a &&& b) = f a &&& f b)
    (ho : ∀ a b, f (a ||| b) = f a ||| f b) (hx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    {mask goal k : ℕ} {av : Finset ℕ} (h : build bop (uop mask) goal k av) :
    build bop (uop (f mask)) (f goal) k (av.image f) := by
  induction k generalizing av with
  | zero => exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rcases h with skip | ⟨a, ma, b, mb, _, z, hz, hrun⟩ | ⟨a, ma, z, hz, hrun⟩
    · exact Or.inl (ih skip)
    · have tail := ih hrun
      rw [Finset.image_insert] at tail
      have zmem : f z ∈ bop (f a) (f b) := by
        simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inl (ha _ _)
        · exact Or.inr (ho _ _)
      by_cases eq : f a = f b
      · have za : f z = f a := by simpa [bop, ← eq] using zmem
        rw [za, Finset.insert_eq_of_mem (Finset.mem_image_of_mem f ma)] at tail
        exact Or.inl tail
      · exact Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ma, f b,
          Finset.mem_image_of_mem f mb, eq, f z, zmem, tail⟩)
    · have tail := ih hrun
      rw [Finset.image_insert] at tail
      simp only [uop, Finset.mem_singleton] at hz
      exact Or.inr (Or.inr ⟨_, Finset.mem_image_of_mem f ma, f z,
        by simpa [uop, hz] using hx mask a, tail⟩)

theorem rejectPacked (K Nb J goal mask : ℕ) (init : List ℕ) (hnd : init.Nodup)
    (hprs : (List.range J).all (fun j => (goal.testBit (Nb+j) && !goal.testBit (Nb+J+j)) &&
      (mask.testBit (Nb+j) == mask.testBit (Nb+J+j))) = true)
    (hsearch : init.sublists.all (fun l => !LS goal mask Nb J true K l) = true) :
    ¬ build bop (uop mask) goal K init.toFinset := by
  intro hb
  change build bop (uopN mask true) goal K init.toFinset at hb
  obtain ⟨S, hS, hlive⟩ := compress hb
  have hall : ∀ pq ∈ prsOf Nb J, (goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false) ∧
      mask.testBit pq.1 = mask.testBit pq.2 := by
    intro pq hpq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hpq
    have := List.all_eq_true.mp hprs j hj
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    exact this
  have hO : ∀ pq ∈ prsOf Nb J, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false :=
    fun pq hpq => (hall pq hpq).1
  have hD : ∀ pq ∈ prsOf Nb J, Dpq pq goal := by
    intro pq hpq
    have := hO pq hpq
    unfold Dpq
    rw [this.1, this.2]
    simp
  have hM : ∀ pq ∈ prsOf Nb J, mask.testBit pq.1 = mask.testBit pq.2 :=
    fun pq hpq => (hall pq hpq).2
  let l := init.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ init.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hc := LS_complete goal mask Nb J true hD hM hO K l hl_nd (hl_fs ▸ hlive)
  have hf := List.all_eq_true.mp hsearch l hl_sub
  rw [hc] at hf
  exact Bool.noConfusion hf

end PEqualNP.Outside.L_meta_55999_not_aux.Four

namespace PEqualNP.Outside.L_meta_55999_not_aux

open PEqualNP.Outside.L_meta_55999_not_aux.Search

private abbrev liveW (M T k : ℕ) (s : Finset ℕ) := live bop (uopN M true) T k s

private theorem firstLive {M T : ℕ} {k : ℕ} {s : Finset ℕ} (h : liveW M T (k+1) s) :
    s = {T} ∨ (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset ℕ, s = insert a (insert b rest) ∧ liveW M T k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uopN M true a, z ∉ s ∧ ∃ rest : Finset ℕ,
      s = insert a rest ∧ liveW M T k (insert z rest)) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | bs | us
    · rcases ih skip with h | ⟨a,ha,b,hb,ne,z,hz,new,r,hr,hc⟩ | ⟨a,ha,z,hz,new,r,hr,hc⟩
      · exact .inl h
      · exact .inr (.inl ⟨a,ha,b,hb,ne,z,hz,new,r,hr,Or.inl hc⟩)
      · exact .inr (.inr ⟨a,ha,z,hz,new,r,hr,Or.inl hc⟩)
    · exact .inr (.inl bs)
    · exact .inr (.inr us)

theorem liveChild {M T k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : liveW M T (k+1) ws.toFinset) :
    ws = [T] ∨ ∃ c ∈ kidsN M true ws, c.Nodup ∧ liveW M T k c.toFinset := by
  rcases firstLive h with hg | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn hg)
  · right
    obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : ℕ} (mem : (a,b,r) ∈ pairs ws) (perm : ws.Perm (a::b::r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ bop a b) :
        ∃ c ∈ kidsN M true ws, c.Nodup ∧ liveW M T k c.toFinset := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have nz : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
      have new : ws.contains z = false := by simpa using fun hh => hout (List.mem_toFinset.mpr hh)
      refine ⟨z::kept, ?_, List.nodup_cons.mpr ⟨nz,hnk⟩, ?_⟩
      · apply List.mem_append_left
        apply List.mem_flatMap.mpr
        refine ⟨(a,b,r),mem, List.mem_flatMap.mpr ⟨z, ?_, ?_⟩⟩
        · simpa [bop] using hop
        · simp [hk]
          simpa using hout
      · simpa [hfin] using tail
    rcases hm with hm | hm
    · exact go hm hp hs hz
    · exact go hm (hp.trans (.swap _ _ _)) (by rw [hs,Finset.insert_comm]) (bop_comm a b ▸ hz)
  · right
    obtain ⟨r, hm, hp⟩ := pick_one (ws := ws) (List.mem_toFinset.mp ha)
    simp only [uopN, if_true, Finset.mem_singleton] at hz
    subst z
    obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept1 hp hn hs
    have nz : M ^^^ a ∉ kept := by
      intro hu
      apply hout
      rw [hs]
      exact Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu)
    have new : ws.contains (M ^^^ a) = false := by simpa using fun hh => hout (List.mem_toFinset.mpr hh)
    refine ⟨(M^^^a)::kept, ?_, List.nodup_cons.mpr ⟨nz,hnk⟩, ?_⟩
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨(a,r),hm,?_⟩
      simp
      exact ⟨by simpa using hout, by simpa using hk⟩
    · simpa [hfin] using tail

end PEqualNP.Outside.L_meta_55999_not_aux

namespace PEqualNP.Outside.L_meta_55999_not_aux
open PEqualNP.Outside.L_meta_55999_not_aux.Search
open PEqualNP.Outside.L_meta_55999_not_aux.Four
def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::bs => if a ≤ b then a::b::bs else b :: ins a bs

def normState : List ℕ → List ℕ
  | [] => []
  | a::xs => ins a (normState xs)

private theorem ins_perm (a : ℕ) (ws : List ℕ) : (ins a ws).Perm (a :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons b bs ih =>
    simp only [ins]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap a b bs)

theorem normState_perm (ws : List ℕ) : (normState ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons a as ih => exact (ins_perm a (normState as)).trans (ih.cons a)

def hashState (ws : List Nat) : Fin 256 :=
  ⟨(ws.foldl (fun h w => (h*257+w*17+w/256)%256) 0)%256, Nat.mod_lt _ (by decide)⟩

def inKnown (bucket : Nat → Fin 256 → List (List Nat)) (k : Nat) (c : List Nat) : Bool :=
  let u := normState c
  (bucket k (hashState u)).contains u

def checkMove (bucket : Nat → Fin 256 → List (List Nat)) (basic extra : Nat → List Nat → Bool)
    (k : Nat) (c : List Nat) : Bool :=
  !basic k c || inKnown bucket k c || !extra k c

def checkNode (M T : Nat) (bucket : Nat → Fin 256 → List (List Nat))
    (basic extra : Nat → List Nat → Bool) (k : Nat) (s : List Nat) : Bool :=
  s != [T] && (kidsN M true s).all (checkMove bucket basic extra k)

theorem bucketDenies {M T K : Nat} (bucket : Nat → Fin 256 → List (List Nat))
    (basic extra : Nat → List Nat → Bool)
    (basicOK : ∀ k s, s.Nodup → live bop (uopN M true) T k s.toFinset → basic k s = true)
    (extraOK : ∀ k s, s.Nodup → live bop (uopN M true) T k s.toFinset → extra k s = true)
    (base : ∀ i, (bucket 0 i).all (fun s => s != [T]) = true)
    (step : ∀ k < K, ∀ i, (bucket (k+1) i).all (checkNode M T bucket basic extra k) = true) :
    ∀ k ≤ K, ∀ i, ∀ s ∈ bucket k i, s.Nodup → ¬ live bop (uopN M true) T k s.toFinset := by
  intro k
  induction k with
  | zero =>
    intro _ i s hs hn hl
    have hx := List.all_eq_true.mp (base i) s hs
    simpa [singleton_list hn hl] using hx
  | succ k ih =>
    intro hk i s hs hn hl
    have hx := List.all_eq_true.mp (step k (by omega) i) s hs
    change (s != [T] && _) = true at hx
    simp only [Bool.and_eq_true] at hx
    have hboth := hx
    rcases liveChild hn hl with hsingle | ⟨c,hc,hcn,hcl⟩
    · simpa [hsingle] using hboth.1
    · have hm := List.all_eq_true.mp hboth.2 c hc
      have hg := basicOK k c hcn hcl
      have he := extraOK k c hcn hcl
      have hnode : normState c ∈ bucket k (hashState (normState c)) := by
        simpa [checkMove,hg,he,inKnown] using hm
      have perm := normState_perm c
      have eq : (normState c).toFinset = c.toFinset := List.toFinset_eq_of_perm _ _ perm
      exact ih (by omega) _ _ hnode (perm.nodup_iff.mpr hcn) (eq ▸ hcl)

theorem rootDenies {M T K : Nat} (bucket : Nat → Fin 256 → List (List Nat))
    (basic extra : Nat → List Nat → Bool) (start : List Nat) (hn : start.Nodup)
    (basicOK : ∀ k s, s.Nodup → live bop (uopN M true) T k s.toFinset → basic k s = true)
    (extraOK : ∀ k s, s.Nodup → live bop (uopN M true) T k s.toFinset → extra k s = true)
    (base : ∀ i, (bucket 0 i).all (fun s => s != [T]) = true)
    (step : ∀ k < K, ∀ i, (bucket (k+1) i).all (checkNode M T bucket basic extra k) = true)
    (roots : start.sublists.all (checkMove bucket basic extra K) = true) :
    ¬ build bop (uopN M true) T K start.toFinset := by
  intro h
  obtain ⟨s, hsub, hs⟩ := compress h
  let w := start.filter (fun a => a ∈ s)
  have hw : w.Sublist start := List.filter_sublist
  have hwmem : w ∈ start.sublists := List.mem_sublists.mpr hw
  have hn' : w.Nodup := hw.nodup hn
  have eq : w.toFinset = s := by
    ext i
    simp only [w,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp (hsub hi),hi⟩⟩
  have livew : live bop (uopN M true) T K w.toFinset := eq ▸ hs
  have hr := List.all_eq_true.mp roots _ hwmem
  have hb := basicOK _ _ hn' livew
  have he := extraOK _ _ hn' livew
  have known : normState w ∈ bucket K (hashState (normState w)) := by
    simpa [checkMove,hb,he,inKnown] using hr
  have perm := normState_perm w
  have nfin : (normState w).toFinset = w.toFinset := List.toFinset_eq_of_perm _ _ perm
  exact bucketDenies bucket basic extra basicOK extraOK base step K (by omega) _ _
    known (perm.nodup_iff.mpr hn') (nfin ▸ livew)

def sepPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(4,14),(5,1),(5,6),(5,7),(8,14),(9,2),(9,6),(9,10),(9,11),(12,3),(12,7),(12,10),(12,13),(0,14),(4,1),(4,2),(4,3),(4,11),(4,13),(5,14),(8,1),(8,6),(8,7),(8,11),(8,13),(9,14),(12,14),(0,6),(0,7),(0,10),(0,11),(0,13),(5,2),(5,3),(5,10),(5,11),(5,13),(9,1),(9,3),(9,7),(9,13),(12,1),(12,2),(12,6),(12,11),(4,6),(4,7),(4,10),(8,2),(8,3),(8,10)]

def basicCheck (k : Nat) (ws : List Nat) : Bool :=
  decide (ws.length ≤ k+1) &&
    (if ws.length = k+1 then monOK sepPairs ws else sepOK sepPairs ws)

theorem basicCheck_sound (k : Nat) (ws : List Nat) (hn : ws.Nodup)
    (h : live bop (uopN 32767 true) 4913 k ws.toFinset) :
    basicCheck k ws = true := by
  have hcard := live_card h
  rw [List.toFinset_card_of_nodup hn] at hcard
  simp only [basicCheck, Bool.and_eq_true]
  refine ⟨decide_eq_true hcard, ?_⟩
  change (if ws.length = k+1 then monOK sepPairs ws else sepOK sepPairs ws) = true
  split
  · rename_i equal
    exact mon_of_live 4913 32767 sepPairs true (by decide +kernel) hn h (.inr equal)
  · exact sep_of_live 4913 32767 sepPairs true (by unfold Dpq; decide +kernel) (by decide +kernel) h

def nibTable : Nat → Nat
  | 0 => (((((((((((((((((((((((((((((((((106430900353092 <<< 60 ||| 414331199004147719) <<< 60 ||| 415745704504) <<< 60 ||| 307863255777280000) <<< 60 ||| 1619550208) <<< 60 ||| 217370700032753665) <<< 60 ||| 123145308637280) <<< 60 ||| 849104297000960) <<< 60 ||| 16460) <<< 60 ||| 288268326570819591) <<< 60 ||| 864708722520227904) <<< 60 ||| 343399619830824960) <<< 60 ||| 0) <<< 60 ||| 288375511720395008) <<< 60 ||| 136339710308352) <<< 60 ||| 1126466842657793) <<< 60 ||| 0) <<< 60 ||| 2251670167936) <<< 60 ||| 309622476462100480) <<< 60 ||| 504403167061082145) <<< 60 ||| 577670215093977088) <<< 60 ||| 34079232) <<< 60 ||| 4508032033651712) <<< 60 ||| 72065290619455490) <<< 60 ||| 17609500131328) <<< 60 ||| 4) <<< 60 ||| 288232609539162112) <<< 60 ||| 558447453423009792) <<< 60 ||| 19140307140494336) <<< 60 ||| 0) <<< 60 ||| 0) <<< 60 ||| 8521231894272) <<< 60 ||| 0) <<< 60 ||| 0)
  | 1 => (((((((((((((((((((((((((((((((((14362421756041 <<< 60 ||| 578432142300545144) <<< 60 ||| 56103209984) <<< 60 ||| 619244952924209152) <<< 60 ||| 504403158484648716) <<< 60 ||| 2418955645878334) <<< 60 ||| 140737489211395) <<< 60 ||| 54052644456497152) <<< 60 ||| 2064) <<< 60 ||| 9147971371729144) <<< 60 ||| 2216647653851144) <<< 60 ||| 72093328301096960) <<< 60 ||| 1116897105751834624) <<< 60 ||| 36310411582640135) <<< 60 ||| 16643031040) <<< 60 ||| 141837545244688) <<< 60 ||| 0) <<< 60 ||| 343598448640) <<< 60 ||| 612612761197207559) <<< 60 ||| 576460753645604928) <<< 60 ||| 2392537562088448) <<< 60 ||| 31525197396836368) <<< 60 ||| 288239723879596035) <<< 60 ||| 1008815112624033792) <<< 60 ||| 73183530451992576) <<< 60 ||| 0) <<< 60 ||| 28687) <<< 60 ||| 576599292781789184) <<< 60 ||| 0) <<< 60 ||| 69806069109489664) <<< 60 ||| 0) <<< 60 ||| 504403159305684992) <<< 60 ||| 0) <<< 60 ||| 0)
  | 2 => (((((((((((((((((((((((((((((((((160535342498096 <<< 60 ||| 15779091898699648) <<< 60 ||| 627091181633) <<< 60 ||| 216172846539341839) <<< 60 ||| 2449574928) <<< 60 ||| 293578641227386752) <<< 60 ||| 2251799823253900) <<< 60 ||| 73204384665698304) <<< 60 ||| 513) <<< 60 ||| 36314678635794176) <<< 60 ||| 141864453414060034) <<< 60 ||| 4645453840777231) <<< 60 ||| 281479003242496) <<< 60 ||| 9025345558806584) <<< 60 ||| 1065152413696) <<< 60 ||| 35255256089088) <<< 60 ||| 0) <<< 60 ||| 9895743062033) <<< 60 ||| 986193243668728) <<< 60 ||| 38655246336) <<< 60 ||| 76561197691895808) <<< 60 ||| 1080863910719916096) <<< 60 ||| 299082195140856) <<< 60 ||| 140737488945160) <<< 60 ||| 288231544382816256) <<< 60 ||| 0) <<< 60 ||| 229616) <<< 60 ||| 8866528338378752) <<< 60 ||| 0) <<< 60 ||| 1080881503006621696) <<< 60 ||| 3) <<< 60 ||| 576460818875449344) <<< 60 ||| 0) <<< 60 ||| 0)
  | 3 => (((((((((((((((((((((((((((((((((146312103426 <<< 60 ||| 144379071403454464) <<< 60 ||| 571531654) <<< 60 ||| 9570149208162304) <<< 60 ||| 193) <<< 60 ||| 18051785931366400) <<< 60 ||| 1080863910568919040) <<< 60 ||| 869265242855571456) <<< 60 ||| 34) <<< 60 ||| 72629477523386368) <<< 60 ||| 144131680750272512) <<< 60 ||| 153406096227172352) <<< 60 ||| 0) <<< 60 ||| 0) <<< 60 ||| 1080866109843832832) <<< 60 ||| 0) <<< 60 ||| 0) <<< 60 ||| 9144506464) <<< 60 ||| 153138880038571776) <<< 60 ||| 35720728) <<< 60 ||| 432943698553077760) <<< 60 ||| 12) <<< 60 ||| 73185830658638336) <<< 60 ||| 67553994410557440) <<< 60 ||| 54329077678473216) <<< 60 ||| 2) <<< 60 ||| 148654530421067520) <<< 60 ||| 9008230046892032) <<< 60 ||| 9587881014198272) <<< 60 ||| 0) <<< 60 ||| 0) <<< 60 ||| 67554131865239552) <<< 60 ||| 0) <<< 60 ||| 0)
  | _ => 0

def packedSrc (i : Nat) : Nat :=
  if i < 54 then (sepPairs.getD i (0,0)).1 else (sepPairs.getD (i-54) (0,0)).2

def nibVal (b d : Nat) : Nat := (nibTable b >>> (128*d)) &&& (2^108-1)

def tile (b w : Nat) := nibVal b ((w >>> (4*b)) % 16)

def packed (w : Nat) := tile 0 w ||| tile 1 w ||| tile 2 w ||| tile 3 w

def packedBasic (k : Nat) (ws : List Nat) : Bool :=
  decide (ws.length ≤ k+1) &&
    (if ws.length = k+1 then monF 0 54 (ws.map packed) else sepF 0 54 (ws.map packed))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nibTable_spec : ∀ b : Fin 4, ∀ d : Fin 16, ∀ i : Fin 108,
    (nibVal b d).testBit i =
      (decide (packedSrc i / 4 = b.val) && d.val.testBit (packedSrc i % 4)) := by
  decide +kernel

theorem packed_bit (w : ℕ) (i : Fin 108) : (packed w).testBit i = w.testBit (packedSrc i) := by
  have bh : ∀ j : Fin 108, packedSrc j < 15 := by decide +kernel
  have hs := bh i
  have slot (b : Nat) (hb : b < 4) :
      (tile b w).testBit i =
        (decide (packedSrc i / 4 = b) && w.testBit (4*b+packedSrc i%4)) := by
    unfold tile
    rw [nibTable_spec ⟨b,hb⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ i]
    change (decide (packedSrc i / 4 = b) && (((w >>> (4*b)) % 2^4).testBit (packedSrc i % 4))) = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [Nat.mod_lt (packedSrc i) (by decide : 0 < 4)]
  unfold packed
  simp only [Nat.testBit_or]
  rw [slot 0 (by decide), slot 1 (by decide), slot 2 (by decide), slot 3 (by decide)]
  let j := packedSrc i
  change ((((decide (j/4=0) && w.testBit (4*0+j%4)) || (decide (j/4=1) && w.testBit (4*1+j%4))) ||
    (decide (j/4=2) && w.testBit (4*2+j%4))) || (decide (j/4=3) && w.testBit (4*3+j%4))) = w.testBit j
  have dj : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 := by dsimp [j]; omega
  rcases dj with h | h | h | h <;> simp [h] <;> congr 1 <;> omega

theorem packedBasic_sound (k : ℕ) (ws : List ℕ) (hn : ws.Nodup)
    (h : live bop (uopN 32767 true) 4913 k ws.toFinset) :
    packedBasic k ws = true := by
  have card := live_card h
  rw [List.toFinset_card_of_nodup hn] at card
  have edge : ∀ j : Fin 54, (packedSrc j, packedSrc (54+j.val)) ∈ sepPairs := by decide +kernel
  have moved (w : ℕ) (i : ℕ) (hi : i < 108) :
      (packed w).testBit i = w.testBit (packedSrc i) := packed_bit w ⟨i,hi⟩
  simp only [packedBasic, Bool.and_eq_true]
  refine ⟨decide_eq_true card, ?_⟩
  split
  · rename_i he
    apply monF_of
    have hm := mon_of_live 4913 32767 sepPairs true (by decide +kernel) hn h (.inr he)
    simp only [monOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm
    simp only [monOK, prsOf,List.all_map,List.all_eq_true,List.mem_range,Function.comp_def,
      List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', zero_add]
    intro i hi
    obtain ⟨w, hw, h1, h2⟩ := hm _ (edge ⟨i,hi⟩)
    exact ⟨packed w,List.mem_map.mpr ⟨w,hw,rfl⟩,(moved w i (by omega)).trans h1,
      (moved w (54+i) (by omega)).trans h2⟩
  · apply sepF_of
    have hs := sep_of_live 4913 32767 sepPairs true (by unfold Dpq; decide +kernel) (by decide +kernel) h
    simp only [sepOK,List.all_eq_true,List.any_eq_true,bne_iff_ne] at hs
    simp only [sepOK,prsOf,List.all_map,List.all_eq_true,List.mem_range,Function.comp_def,
      List.any_eq_true,bne_iff_ne,zero_add]
    intro i hi
    obtain ⟨w,hw,hd⟩ := hs _ (edge ⟨i,hi⟩)
    exact ⟨packed w,List.mem_map.mpr ⟨w,hw,rfl⟩,by
      rwa [moved w i (by omega), moved w (54+i) (by omega)]⟩

def symPosList : Fin 4 → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  | 1 => [5, 1, 6, 7, 8, 0, 2, 3, 4, 9, 10, 11, 12, 13, 14]
  | 2 => [0, 1, 3, 2, 4, 5, 7, 6, 8, 12, 10, 13, 9, 11, 14]
  | _ => [5, 1, 7, 6, 8, 0, 3, 2, 4, 12, 10, 13, 9, 11, 14]

def symPos (b : Fin 4) (i : Nat) : Nat :=
  (symPosList b).getD i i

def symWire (b : Fin 4) (w : Nat) : Nat :=
  ((w >>> 15) <<< 15) ||| enc ((List.range 15).map (fun j => w.testBit (symPos b j)))

theorem symPos_high (b : Fin 4) (i : Nat) (hi : 15 ≤ i) : symPos b i = i := by
  have len : ∀ e : Fin 4, (symPosList e).length = 15 := by decide +kernel
  have ht : (symPosList b).length ≤ i := by rw [len]; omega
  simp [symPos, List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]

theorem symWire_bit (b : Fin 4) (w i : Nat) :
    (symWire b w).testBit i = w.testBit (symPos b i) := by
  simp only [symWire, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_enc,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < 15
  · simp [List.getElem?_range hi,show ¬ 15 ≤ i by omega]
  · have hie : 15 ≤ i := by omega
    simp [List.getElem?_eq_none (show (List.range 15).length ≤ i by simpa using hie),hie,show 15 + (i-15)=i by omega,symPos_high b i hie]

theorem symPos_twice (b : Fin 4) (i : Nat) : symPos b (symPos b i) = i := by
  by_cases hi : i < 15
  · have h : ∀ b : Fin 4, ∀ j : Fin 15, symPos b (symPos b j) = j := by decide +kernel
    exact h b ⟨i,hi⟩
  · rw [symPos_high b i (by omega),symPos_high b i (by omega)]

theorem symWire_inj (b : Fin 4) : Function.Injective (symWire b) := by
  intro a x h
  apply Nat.eq_of_testBit_eq
  intro i
  have t := congrArg (fun u : ℕ => u.testBit (symPos b i)) h
  simpa only [symWire_bit,symPos_twice] using t

theorem symWire_and (b : Fin 4) (a x : ℕ) :
    symWire b (a &&& x) = symWire b a &&& symWire b x := by
  apply Nat.eq_of_testBit_eq
  simp [symWire_bit,Nat.testBit_and]

theorem symWire_or (b : Fin 4) (a x : ℕ) :
    symWire b (a ||| x) = symWire b a ||| symWire b x := by
  apply Nat.eq_of_testBit_eq
  simp [symWire_bit,Nat.testBit_or]

theorem symWire_xor (b : Fin 4) (a x : ℕ) :
    symWire b (a ^^^ x) = symWire b a ^^^ symWire b x := by
  apply Nat.eq_of_testBit_eq
  simp [symWire_bit,Nat.testBit_xor]

theorem symWire_live (b : Fin 4) {k : ℕ} {s : Finset ℕ}
    (h : live bop (uopN 32767 true) 4913 k s) :
    live bop (uopN 32767 true) 4913 k (s.image (symWire b)) := by
  have hm : ∀ e : Fin 4, symWire e 32767 = 32767 ∧ symWire e 4913 = 4913 := by decide +kernel
  have inj := symWire_inj b
  induction k generalizing s with
  | zero =>
    change s = {4913} at h
    change Finset.image _ s = {4913}
    simp [h,(hm b).2]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, x, hx, neq, z, hz, hn, r, hr, tail⟩ |
        ⟨a, ha, z, hz, hn, r, hr, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha,
        _, Finset.mem_image_of_mem _ hx, fun eq => neq (inj eq), symWire b z, ?_, ?_, r.image (symWire b), ?_, ?_⟩)
      · simp only [bop,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inl (symWire_and b a x)
        · exact Or.inr (symWire_or b a x)
      · intro hm
        obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hm
        exact hn (inj ey ▸ hy)
      · simp [hr]
      · simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨_, Finset.mem_image_of_mem _ ha, symWire b z, ?_, ?_, r.image (symWire b), ?_, ?_⟩)
      · simp [uopN] at hz ⊢
        rw [hz,symWire_xor,(hm b).1]
      · intro hm
        obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hm
        exact hn (inj ey ▸ hy)
      · simp [hr]
      · simpa only [Finset.image_insert] using ih tail

def symState (b : Fin 4) (ws : List ℕ) : List ℕ :=
  if b = 0 then ws else ws.map (symWire b)

theorem symState_live {k : ℕ} {ws : List ℕ} (b : Fin 4) (hn : ws.Nodup)
    (h : live bop (uopN 32767 true) 4913 k ws.toFinset) :
    (symState b ws).Nodup ∧ live bop (uopN 32767 true) 4913 k (symState b ws).toFinset := by
  by_cases hb : b = 0
  · simpa [symState,hb] using And.intro hn h
  · simp only [symState,if_neg hb]
    have he : (ws.map (symWire b)).toFinset = ws.toFinset.image (symWire b) := by
      ext x
      simp
    exact ⟨hn.map (symWire_inj b), he ▸ symWire_live b h⟩

def coverBucket (reps : ℕ → Fin 256 → List (List ℕ)) (k : ℕ) :
    List (List ℕ) → List (Fin 4) → Bool
  | [], [] => true
  | s::ss, t::ts => inKnown reps k (symState t s) && coverBucket reps k ss ts
  | _, _ => false

theorem coverBucket_member {reps : ℕ → Fin 256 → List (List ℕ)} {k : ℕ}
    {ss : List (List ℕ)} {ts : List (Fin 4)}
    (hc : coverBucket reps k ss ts = true) {s : List ℕ} (hs : s ∈ ss) :
    ∃ t : Fin 4, inKnown reps k (symState t s) = true := by
  induction ss generalizing ts with
  | nil => simp at hs
  | cons w ws ih =>
    cases ts with
    | nil => simp [coverBucket] at hc
    | cons t ts =>
      simp only [coverBucket,Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨t,hc.1⟩
      · exact ih hc.2 hs
theorem bucketDeniesSym {K : Nat} (bucket : Nat → Fin 256 → List (List Nat))
    (reps : ℕ → Fin 256 → List (List ℕ)) (tags : ℕ → Fin 256 → List (Fin 4))
    (basic extra : Nat → List Nat → Bool)
    (basicOK : ∀ k s, s.Nodup → live bop (uopN 32767 true) 4913 k s.toFinset → basic k s = true)
    (extraOK : ∀ k s, s.Nodup → live bop (uopN 32767 true) 4913 k s.toFinset → extra k s = true)
    (base : ∀ i, (bucket 0 i).all (fun s => s != [4913]) = true)
    (cover : ∀ k < K, ∀ i, coverBucket reps (k+1) (bucket (k+1) i) (tags (k+1) i) = true)
    (step : ∀ k < K, ∀ i, (reps (k+1) i).all (checkNode 32767 4913 bucket basic extra k) = true) :
    ∀ k ≤ K, ∀ i, ∀ s ∈ bucket k i, s.Nodup → ¬ live bop (uopN 32767 true) 4913 k s.toFinset := by
  intro k
  induction k with
  | zero =>
    intro _ i s hs hn hl
    have hx := List.all_eq_true.mp (base i) s hs
    simpa [singleton_list hn hl] using hx
  | succ k ih =>
    intro hk i s hs hn hl
    obtain ⟨b, hb⟩ := coverBucket_member (cover k (by omega) i) hs
    let r := normState (symState b s)
    have hr : r ∈ reps (k+1) (hashState r) := by simpa [inKnown,r] using hb
    have hx := List.all_eq_true.mp (step k (by omega) (hashState r)) r hr
    obtain ⟨hnl,hll⟩ := symState_live b hn hl
    have perm := normState_perm (symState b s)
    have hnr : r.Nodup := perm.nodup_iff.mpr hnl
    have eqr : r.toFinset = (symState b s).toFinset := List.toFinset_eq_of_perm _ _ perm
    have hlr : live bop (uopN 32767 true) 4913 (k+1) r.toFinset := eqr ▸ hll
    change (r != [4913] && _) = true at hx
    simp only [Bool.and_eq_true] at hx
    have hboth := hx
    rcases liveChild hnr hlr with hsingle | ⟨c,hc,hcn,hcl⟩
    · simpa [hsingle] using hboth.1
    · have hm := List.all_eq_true.mp hboth.2 c hc
      have hg := basicOK k c hcn hcl
      have he := extraOK k c hcn hcl
      have hnode : normState c ∈ bucket k (hashState (normState c)) := by
        simpa [checkMove,hg,he,inKnown] using hm
      have perm := normState_perm c
      have eq : (normState c).toFinset = c.toFinset := List.toFinset_eq_of_perm _ _ perm
      exact ih (by omega) _ _ hnode (perm.nodup_iff.mpr hcn) (eq ▸ hcl)

theorem rootDeniesSym {K : Nat} (bucket : Nat → Fin 256 → List (List Nat))
    (reps : ℕ → Fin 256 → List (List ℕ)) (tags : ℕ → Fin 256 → List (Fin 4))
    (basic extra : Nat → List Nat → Bool) (start : List Nat) (hn : start.Nodup)
    (basicOK : ∀ k s, s.Nodup → live bop (uopN 32767 true) 4913 k s.toFinset → basic k s = true)
    (extraOK : ∀ k s, s.Nodup → live bop (uopN 32767 true) 4913 k s.toFinset → extra k s = true)
    (base : ∀ i, (bucket 0 i).all (fun s => s != [4913]) = true)
    (cover : ∀ k < K, ∀ i, coverBucket reps (k+1) (bucket (k+1) i) (tags (k+1) i) = true)
    (step : ∀ k < K, ∀ i, (reps (k+1) i).all (checkNode 32767 4913 bucket basic extra k) = true)
    (roots : start.sublists.all (checkMove bucket basic extra K) = true) :
    ¬ build bop (uopN 32767 true) 4913 K start.toFinset := by
  intro h
  obtain ⟨s, hsub, hs⟩ := compress h
  let w := start.filter (fun a => a ∈ s)
  have hw : w.Sublist start := List.filter_sublist
  have hwmem : w ∈ start.sublists := List.mem_sublists.mpr hw
  have hn' : w.Nodup := hw.nodup hn
  have eq : w.toFinset = s := by
    ext i
    simp only [w,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp (hsub hi),hi⟩⟩
  have livew : live bop (uopN 32767 true) 4913 K w.toFinset := eq ▸ hs
  have hr := List.all_eq_true.mp roots _ hwmem
  have hb := basicOK _ _ hn' livew
  have he := extraOK _ _ hn' livew
  have known : normState w ∈ bucket K (hashState (normState w)) := by
    simpa [checkMove,hb,he,inKnown] using hr
  have perm := normState_perm w
  have nfin : (normState w).toFinset = w.toFinset := List.toFinset_eq_of_perm _ _ perm
  exact bucketDeniesSym bucket reps tags basic extra basicOK extraOK base cover step K (by omega) _ _
    known (perm.nodup_iff.mpr hn') (nfin ▸ livew)

def price {α : Type} (c : α → Bool) (s : Finset α) : ℕ := ∑ w ∈ s, (c w).toNat

theorem priceInsert {α : Type} [DecidableEq α] (c : α → Bool) (a : α) (s : Finset α) :
    price c (insert a s) ≤ price c s + (c a).toNat := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · simp [price,Finset.sum_insert h,Nat.add_comm]

theorem priceFresh {α : Type} [DecidableEq α] (c : α → Bool) {z : α} {s : Finset α} (h : z ∉ s) :
    price c (insert z s) = price c s + (c z).toNat := by
  simp [price,Finset.sum_insert h,Nat.add_comm]

theorem liveProject {α β : Type} [DecidableEq α] [DecidableEq β]
    {srcB : α → α → Finset α} {srcU : α → Finset α}
    {dstB : β → β → Finset β} {dstU : β → Finset β}
    (p : α → β) (c : α → Bool) (base : Finset β) (g : α) (hg : c g = false)
    (bs : ∀ a b z, z ∈ srcB a b →
      (p z ∈ dstB (p a) (p b)) ∧
      (c a = true → c b = true → c z = true) ∧
      ((c a = true ∨ c b = true ∨ p a = p b) → p z ∈ insert (p a) (insert (p b) base)))
    (us : ∀ a z, z ∈ srcU a →
      p z ∈ dstU (p a) ∧ (c a = true → p z ∈ base)) :
    ∀ {k s}, live srcB srcU g k s → ∀ av : Finset β, base ⊆ av →
    (∀ x ∈ s, p x ∈ av) → ∃ d, d + price c s ≤ k ∧ build dstB dstU (p g) d av := by
  intro k
  induction k with
  | zero =>
    intro s h av _ m
    change s = {g} at h
    subst s
    exact ⟨0,by simp [price,hg],m _ (by simp)⟩
  | succ k ih =>
    intro s h av ha m
    rcases h with skip | ⟨a,_,b,_,_,z,hz,fresh,r,rfl,h⟩ | ⟨a,_,z,hz,fresh,r,rfl,h⟩
    · obtain ⟨d,hd,hb⟩ := ih skip av ha m
      exact ⟨d,by omega,hb⟩
    · have pa := m a (by simp)
      have pb := m b (by simp)
      obtain ⟨hzop,hcz,hconst⟩ := bs a b z hz
      have wr := priceFresh c (z := z) (s := r) (by intro hh; exact fresh (by simp [hh]))
      have wa := priceInsert c a (insert b r)
      have wb := priceInsert c b r
      have priceAB : (c a).toNat + (c b).toNat ≤ (c z).toNat + 1 := by
        cases h₁ : c a <;> cases h₂ : c b <;> cases h₃ : c z <;> simp_all
      obtain ⟨d,hd,hb⟩ := ih h (insert (p z) av) (ha.trans (Finset.subset_insert _ _)) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hr
        · simp
        · exact Finset.mem_insert_of_mem (m x (by simp [hr])))
      by_cases hzav : p z ∈ av
      · rw [Finset.insert_eq_of_mem hzav] at hb
        exact ⟨d,by omega,hb⟩
      · have no : ¬ (c a = true ∨ c b = true ∨ p a = p b) := by
          intro hc
          apply hzav
          have hh := hconst hc
          rcases Finset.mem_insert.mp hh with e | hm
          · exact e ▸ pa
          rcases Finset.mem_insert.mp hm with e | hm
          · exact e ▸ pb
          · exact ha hm
        have ca : c a = false := by cases h' : c a <;> simp_all
        have cb : c b = false := by cases h' : c b <;> simp_all
        have np : p a ≠ p b := fun he => no (Or.inr (Or.inr he))
        simp [ca,cb] at wa wb
        exact ⟨d+1,by omega,Or.inr (Or.inl ⟨p a,pa,p b,pb,np,p z,hzop,hb⟩)⟩
    · have pa := m a (by simp)
      obtain ⟨hzop,hconst⟩ := us a z hz
      have wr := priceFresh c (z := z) (s := r) (by intro hh; exact fresh (by simp [hh]))
      have wa := priceInsert c a r
      obtain ⟨d,hd,hb⟩ := ih h (insert (p z) av) (ha.trans (Finset.subset_insert _ _)) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hr
        · simp
        · exact Finset.mem_insert_of_mem (m x (by simp [hr])))
      by_cases hzav : p z ∈ av
      · rw [Finset.insert_eq_of_mem hzav] at hb
        have one : (c a).toNat ≤ 1 := by cases c a <;> decide
        exact ⟨d,by omega,hb⟩
      · have ca : c a = false := by
          cases h' : c a
          · rfl
          · exact False.elim (hzav (ha (hconst h')))
        simp [ca] at wa
        exact ⟨d+1,by omega,Or.inr (Or.inr ⟨p a,pa,p z,hzop,hb⟩)⟩

def bitProject : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, w => Nat.bit (w.testBit r) (bitProject rs w)

def projections : List (List ℕ) := [[5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 2, 3, 4, 9, 10, 11, 12, 13, 14], [0, 1, 3, 4, 5, 7, 8, 12, 13, 14], [0, 1, 2, 4, 5, 6, 8, 9, 11, 14], [0, 1, 2, 3, 5, 6, 7, 9, 10, 12]]

def coneChunk0 (v : ℕ) : List ℕ := if v < 16 then if v < 8 then if v < 4 then if v < 2 then if v < 1 then [] else [1004,1022,1] else if v < 3 then [2] else [1004,19,3] else if v < 6 then if v < 5 then [4] else [890,133,5] else if v < 7 then [502,6] else [183,7] else if v < 12 then if v < 10 then if v < 9 then [8] else [502,521,9] else if v < 11 then [890,10] else [603,11] else if v < 14 then if v < 13 then [1004,12] else [909,13] else if v < 15 then [1004,1022,14] else [] else if v < 24 then if v < 20 then if v < 18 then if v < 17 then [1004,1007,16] else [2,842,1006,17] else if v < 19 then [1004,19,18] else [1004,19] else if v < 22 then if v < 21 then [4,1004,1007,16,20] else [2,1008,416,418,1002,21] else if v < 23 then [4,1004,19,18,22] else [1008,416,1000,23] else if v < 28 then if v < 26 then if v < 25 then [8,1004,1007,16,24] else [2,1008,832,834,998,25] else if v < 27 then [8,1004,19,18,26] else [1008,832,996,27] else if v < 30 then if v < 29 then [1004,12,1007,16,28] else [2,1008,1004,992,994,29] else if v < 31 then [1004,12,19,18,30] else [1004,19,31]

def coneChunk1 (v : ℕ) : List ℕ := if v < 48 then if v < 40 then if v < 36 then if v < 34 then if v < 33 then [32] else [32,1004,1022,1,33] else if v < 35 then [431,34] else [431,1004,19,115,35] else if v < 38 then if v < 37 then [127,36] else [127,890,133,421,37] else if v < 39 then [2,127,36,38] else [183,32,47,39] else if v < 44 then if v < 42 then if v < 41 then [8,32,40] else [32,502,521,9,41] else if v < 43 then [431,8,122,42] else [431,603,635,43] else if v < 46 then if v < 45 then [127,8,428,44] else [127,909,941,45] else if v < 47 then [127,890,10,430,46] else [32,47] else if v < 56 then if v < 52 then if v < 50 then if v < 49 then [847,176,48] else [2,909,388,390,974,49] else if v < 51 then [183,50] else [909,388,972,51] else if v < 54 then if v < 53 then [127,847,176,436,52] else [127,2,842,181,53] else if v < 55 then [183,4,118,54] else [183,127,55] else if v < 60 then if v < 58 then if v < 57 then [8,847,176,48,56] else [127,847,502,326,697,57] else if v < 59 then [8,183,50,58] else [603,11,183,50,59] else if v < 62 then if v < 61 then [1004,12,847,176,48,60] else [127,847,66,957,61] else if v < 63 then [1004,12,183,50,62] else [183,50,63]

def coneChunk2 (v : ℕ) : List ℕ := if v < 80 then if v < 72 then if v < 68 then if v < 66 then if v < 65 then [64] else [64,1004,1022,1,65] else if v < 67 then [847,66] else [847,1004,19,115,67] else if v < 70 then if v < 69 then [4,64,68] else [64,890,133,5,69] else if v < 71 then [4,847,66,70] else [847,183,247,71] else if v < 76 then if v < 74 then if v < 73 then [127,72] else [127,502,521,841,73] else if v < 75 then [2,127,72,74] else [603,64,79,75] else if v < 78 then if v < 77 then [127,4,844,76] else [127,909,973,77] else if v < 79 then [127,502,6,846,78] else [64,79] else if v < 88 then if v < 84 then if v < 82 then if v < 81 then [431,592,80] else [2,909,776,778,942,81] else if v < 83 then [603,82] else [909,776,940,83] else if v < 86 then if v < 85 then [4,431,592,80,84] else [127,431,890,298,725,85] else if v < 87 then [4,603,82,86] else [603,607,183,247,87] else if v < 92 then if v < 90 then if v < 89 then [127,431,592,856,88] else [127,2,422,601,89] else if v < 91 then [603,8,122,90] else [603,127,91] else if v < 94 then if v < 93 then [1004,12,431,592,80,92] else [127,431,34,989,93] else if v < 95 then [1004,12,603,82,94] else [603,82,95]

def coneChunk3 (v : ℕ) : List ℕ := if v < 112 then if v < 104 then if v < 100 then if v < 98 then if v < 97 then [1004,96] else [1004,96,1022,1,97] else if v < 99 then [1004,1007,98] else [1004,1007,19,115,99] else if v < 102 then if v < 101 then [127,64,484,100] else [1004,96,890,133,5,101] else if v < 103 then [127,847,66,486,102] else [183,7,1004,96,103] else if v < 108 then if v < 106 then if v < 105 then [127,32,872,104] else [1004,96,502,521,9,105] else if v < 107 then [127,431,34,874,106] else [603,11,1004,96,107] else if v < 110 then if v < 109 then [127,1004,108] else [127,909,973,1005,109] else if v < 111 then [2,127,1004,108,110] else [1004,96,111] else if v < 120 then if v < 116 then if v < 114 then if v < 113 then [1008,112] else [2,909,1004,908,910,113] else if v < 115 then [] else [1004,19,115] else if v < 118 then if v < 117 then [127,1008,1012,116] else [127,890,10,1013,117] else if v < 119 then [4,118] else [183,7,119] else if v < 124 then if v < 122 then if v < 121 then [127,1008,1016,120] else [127,502,6,1017,121] else if v < 123 then [8,122] else [603,11,123] else if v < 126 then if v < 125 then [127,1008,1016,1020,124] else [127,2,1021,125] else if v < 127 then [1004,12,126] else [127]

def coneChunk4 (v : ℕ) : List ℕ := if v < 144 then if v < 136 then if v < 132 then if v < 130 then if v < 129 then [890,895,128] else [4,844,894,129] else if v < 131 then [2,890,895,128,130] else [127,1008,1012,116,892,131] else if v < 134 then if v < 133 then [890,133,132] else [890,133] else if v < 135 then [2,890,133,132,134] else [1008,112,888,135] else if v < 140 then if v < 138 then if v < 137 then [8,890,895,128,136] else [4,1008,832,836,886,137] else if v < 139 then [890,10,895,128,138] else [4,1008,890,880,884,139] else if v < 142 then if v < 141 then [8,890,133,132,140] else [1008,832,882,141] else if v < 143 then [890,10,133,132,142] else [890,133,143] else if v < 152 then if v < 148 then if v < 146 then if v < 145 then [32,872,879,144] else [2,127,36,38,878,145] else if v < 147 then [127,909,941,45,877,146] else [127,36,876,147] else if v < 150 then if v < 149 then [431,603,635,43,875,148] else [431,34,874,149] else if v < 151 then [502,32,872,151,150] else [32,872,151] else if v < 156 then if v < 154 then if v < 153 then [8,32,872,879,144,152] else [2,127,36,1008,832,868,870,153] else if v < 155 then [890,10,32,872,879,144,154] else [127,36,1008,832,868,155] else if v < 158 then if v < 157 then [1004,12,32,872,879,144,156] else [431,34,1008,832,866,157] else if v < 159 then [8,502,32,872,151,150,158] else [32,872,151,159]

def coneChunk5 (v : ℕ) : List ℕ := if v < 176 then if v < 168 then if v < 164 then if v < 162 then if v < 161 then [847,176,160] else [4,603,82,86,862,161] else if v < 163 then [2,847,176,160,162] else [431,4,844,179,163] else if v < 166 then if v < 165 then [183,164] else [603,82,858,165] else if v < 167 then [183,2,422,166] else [183,431,167] else if v < 172 then if v < 170 then if v < 169 then [8,847,176,160,168] else [431,847,502,326,697,169] else if v < 171 then [890,10,847,176,160,170] else [431,847,260,763,171] else if v < 174 then if v < 173 then [8,183,164,172] else [909,13,183,164,173] else if v < 175 then [890,10,183,164,174] else [183,164,175] else if v < 184 then if v < 180 then if v < 178 then if v < 177 then [847,176] else [502,6,846,177] else if v < 179 then [909,13,845,178] else [4,844,179] else if v < 182 then if v < 181 then [603,11,843,180] else [2,842,181] else if v < 183 then [183,502,182] else [183] else if v < 188 then if v < 186 then if v < 185 then [8,847,176,184] else [847,1008,1012,1014,838,185] else if v < 187 then [847,176,890,10,186] else [4,1008,832,836,187] else if v < 190 then if v < 189 then [847,176,1004,12,188] else [2,1008,832,834,189] else if v < 191 then [8,183,502,182,190] else [183,191]

def coneChunk6 (v : ℕ) : List ℕ := if v < 208 then if v < 200 then if v < 196 then if v < 194 then if v < 193 then [64,890,895,128,192] else [64,4,844,894,129,193] else if v < 195 then [847,66,890,895,128,194] else [847,66,4,844,894,129,195] else if v < 198 then if v < 197 then [64,890,133,132,196] else [64,890,133,197] else if v < 199 then [847,66,890,133,132,198] else [890,133,847,66,199] else if v < 204 then if v < 202 then if v < 201 then [127,72,890,895,128,200] else [127,72,4,844,894,129,201] else if v < 203 then [2,127,72,890,895,128,200,202] else [4,890,64,79,944,816,820,203] else if v < 206 then if v < 205 then [127,72,890,133,132,204] else [890,133,127,72,205] else if v < 207 then [2,127,72,890,133,132,204,206] else [64,890,133,197,207] else if v < 216 then if v < 212 then if v < 210 then if v < 209 then [32,909,776,808,815,208] else [2,127,36,909,776,812,814,209] else if v < 211 then [32,909,847,781,813,210] else [127,36,909,776,812,211] else if v < 214 then if v < 213 then [502,431,890,298,725,212] else [890,909,941,943,810,213] else if v < 215 then [502,890,288,735,214] else [32,909,776,808,215] else if v < 220 then if v < 218 then if v < 217 then [127,72,32,872,879,144,216] else [2,890,895,127,896,932,804,806,217] else if v < 219 then [32,847,8,122,901,773,805,218] else [890,895,127,896,932,804,219] else if v < 222 then if v < 221 then [8,502,431,890,298,725,212,220] else [431,34,127,896,768,802,221] else if v < 223 then [8,502,890,288,735,214,222] else [32,127,896,768,800,223]

def coneChunk7 (v : ℕ) : List ℕ := if v < 240 then if v < 232 then if v < 228 then if v < 226 then if v < 225 then [64,847,176,160,224] else [1004,96,4,844,894,129,225] else if v < 227 then [1004,1007,847,176,242,226] else [64,431,4,844,179,163,227] else if v < 230 then if v < 229 then [64,183,164,228] else [890,133,1004,96,229] else if v < 231 then [847,66,183,164,230] else [64,183,431,167,231] else if v < 236 then if v < 234 then if v < 233 then [127,72,847,176,160,232] else [64,431,847,502,326,697,169,233] else if v < 235 then [2,127,72,847,176,160,232,234] else [64,431,847,260,763,171,235] else if v < 238 then if v < 237 then [1004,183,247,255,236] else [890,133,127,1004,108,237] else if v < 239 then [2,1004,183,247,255,236,238] else [64,183,164,228,239] else if v < 248 then if v < 244 then if v < 242 then if v < 241 then [909,776,783,240] else [502,6,909,776,782,241] else if v < 243 then [847,176,242] else [4,844,179,243] else if v < 246 then if v < 245 then [1008,112,183,164,244] else [2,909,776,778,245] else if v < 247 then [183,164,246] else [183,247] else if v < 252 then if v < 250 then if v < 249 then [847,176,127,72,248] else [502,6,127,896,768,774,249] else if v < 251 then [8,847,176,184,250] else [4,127,896,768,772,251] else if v < 254 then if v < 253 then [847,176,127,1004,108,252] else [2,127,896,768,770,253] else if v < 255 then [8,183,164,172,254] else [183,247,255]

def coneChunk8 (v : ℕ) : List ℕ := if v < 272 then if v < 264 then if v < 260 then if v < 258 then if v < 257 then [256] else [256,1004,1022,1,257] else if v < 259 then [2,256,258] else [256,1004,19,3,259] else if v < 262 then if v < 261 then [847,260] else [847,890,133,421,261] else if v < 263 then [2,847,260,262] else [847,183,439,263] else if v < 268 then if v < 266 then if v < 265 then [431,264] else [431,502,521,841,265] else if v < 267 then [2,431,264,266] else [431,603,859,267] else if v < 270 then if v < 269 then [4,431,264,268] else [909,256,271,269] else if v < 271 then [431,502,6,846,270] else [256,271] else if v < 280 then if v < 276 then if v < 274 then if v < 273 then [256,1004,1007,16,272] else [256,2,842,1006,17,273] else if v < 275 then [256,1004,19,18,274] else [256,1004,19,275] else if v < 278 then if v < 277 then [847,260,1004,1007,16,276] else [847,260,2,842,1006,17,277] else if v < 279 then [847,260,1004,19,18,278] else [1004,19,847,260,279] else if v < 284 then if v < 282 then if v < 281 then [431,264,1004,1007,16,280] else [431,264,2,842,1006,17,281] else if v < 283 then [431,264,1004,19,18,282] else [1004,19,431,264,283] else if v < 286 then if v < 285 then [4,431,264,1004,1007,16,280,284] else [2,1004,256,271,752,736,738,285] else if v < 287 then [4,431,264,1004,19,18,282,286] else [256,1004,19,275,287]

def coneChunk9 (v : ℕ) : List ℕ := if v < 304 then if v < 296 then if v < 292 then if v < 290 then if v < 289 then [890,288] else [890,288,1004,1022,1,289] else if v < 291 then [2,890,288,290] else [890,288,1004,19,3,291] else if v < 294 then if v < 293 then [890,895,292] else [890,895,133,421,293] else if v < 295 then [2,890,895,292,294] else [183,7,890,288,295] else if v < 300 then if v < 298 then if v < 297 then [431,32,872,296] else [890,288,502,521,9,297] else if v < 299 then [431,890,298] else [431,603,859,891,299] else if v < 302 then if v < 301 then [431,127,36,876,300] else [909,13,890,288,301] else if v < 303 then [4,431,890,298,302] else [890,288,303] else if v < 312 then if v < 308 then if v < 306 then if v < 305 then [890,847,176,436,304] else [890,288,2,842,1006,17,305] else if v < 307 then [890,183,439,306] else [1004,19,890,288,307] else if v < 310 then if v < 309 then [890,895,847,176,436,308] else [256,127,2,842,181,53,309] else if v < 311 then [183,50,847,260,310] else [256,183,127,55,311] else if v < 316 then if v < 314 then if v < 313 then [431,264,847,176,48,312] else [256,127,847,502,326,697,57,313] else if v < 315 then [890,183,439,447,314] else [1004,19,431,890,298,315] else if v < 318 then if v < 317 then [4,431,264,847,176,48,312,316] else [256,127,847,66,957,61,317] else if v < 319 then [4,890,183,439,447,314,318] else [890,183,439,306,319]

def coneChunk10 (v : ℕ) : List ℕ := if v < 336 then if v < 328 then if v < 324 then if v < 322 then if v < 321 then [502,320] else [502,320,1004,1022,1,321] else if v < 323 then [2,502,320,322] else [502,320,1004,19,3,323] else if v < 326 then if v < 325 then [4,502,320,324] else [502,320,890,133,5,325] else if v < 327 then [847,502,326] else [847,183,439,503,327] else if v < 332 then if v < 330 then if v < 329 then [502,511,328] else [502,511,521,841,329] else if v < 331 then [2,502,511,328,330] else [603,11,502,320,331] else if v < 334 then if v < 333 then [4,502,511,328,332] else [909,13,502,320,333] else if v < 335 then [8,847,502,326,334] else [502,320,335] else if v < 344 then if v < 340 then if v < 338 then if v < 337 then [502,431,592,856,336] else [502,320,2,842,1006,17,337] else if v < 339 then [502,603,859,338] else [1004,19,502,320,339] else if v < 342 then if v < 341 then [847,260,431,592,80,340] else [256,127,431,890,298,725,85,341] else if v < 343 then [502,603,859,863,342] else [1004,19,847,502,326,343] else if v < 348 then if v < 346 then if v < 345 then [502,511,431,592,856,344] else [256,127,2,422,601,89,345] else if v < 347 then [603,82,431,264,346] else [256,603,127,91,347] else if v < 350 then if v < 349 then [4,502,511,431,592,856,344,348] else [256,127,431,34,989,93,349] else if v < 351 then [4,603,82,431,264,346,350] else [502,603,859,338,351]

def coneChunk11 (v : ℕ) : List ℕ := if v < 368 then if v < 360 then if v < 356 then if v < 354 then if v < 353 then [32,502,320,352] else [32,502,320,1004,1022,1,321,353] else if v < 355 then [502,431,34,874,354] else [32,502,320,1004,19,3,323,355] else if v < 358 then if v < 357 then [502,127,36,876,356] else [32,502,320,890,133,5,325,357] else if v < 359 then [32,847,502,326,358] else [32,847,183,439,503,327,359] else if v < 364 then if v < 362 then if v < 361 then [32,502,511,328,360] else [32,502,511,521,841,329,361] else if v < 363 then [64,431,890,298,362] else [32,603,11,502,320,331,363] else if v < 366 then if v < 365 then [256,127,1004,108,364] else [32,909,13,502,320,333,365] else if v < 367 then [2,256,127,1004,108,364,366] else [32,502,320,352,367] else if v < 376 then if v < 372 then if v < 370 then if v < 369 then [1008,256,370,368] else [2,1004,256,370,653,652,654,369] else if v < 371 then [256,370] else [256,1004,19,275,371] else if v < 374 then if v < 373 then [1008,112,847,260,372] else [256,127,890,10,1013,117,373] else if v < 375 then [847,260,374] else [847,183,439,263,375] else if v < 380 then if v < 378 then if v < 377 then [1008,112,431,264,376] else [256,127,502,6,1017,121,377] else if v < 379 then [431,264,378] else [431,603,859,267,379] else if v < 382 then if v < 381 then [4,1008,112,431,264,376,380] else [256,127,2,1021,125,381] else if v < 383 then [4,431,264,268,382] else [256,370,383]

def coneChunk12 (v : ℕ) : List ℕ := if v < 400 then if v < 392 then if v < 388 then if v < 386 then if v < 385 then [127,896,384] else [4,603,584,588,638,385] else if v < 387 then [2,127,896,384,386] else [431,127,1004,108,915,387] else if v < 390 then if v < 389 then [909,388] else [603,584,634,389] else if v < 391 then [2,909,388,390] else [909,911,183,439,391] else if v < 396 then if v < 394 then if v < 393 then [431,127,896,968,392] else [431,4,118,905,393] else if v < 395 then [890,10,127,896,384,394] else [431,127,36,987,395] else if v < 398 then if v < 397 then [909,8,428,396] else [909,431,397] else if v < 399 then [890,10,909,388,398] else [909,388,399] else if v < 408 then if v < 404 then if v < 402 then if v < 401 then [32,603,584,616,623,400] else [2,1004,603,635,639,620,622,401] else if v < 403 then [502,127,1004,108,915,402] else [1004,603,635,639,620,403] else if v < 406 then if v < 405 then [32,603,847,587,619,404] else [431,34,603,584,618,405] else if v < 407 then [502,1004,96,927,406] else [32,603,584,616,407] else if v < 412 then if v < 410 then if v < 409 then [431,264,32,872,879,144,408] else [2,127,36,431,592,576,612,614,409] else if v < 411 then [8,502,127,1004,108,915,402,410] else [127,36,431,592,576,612,411] else if v < 414 then if v < 413 then [32,847,8,428,595,579,611,412] else [1004,1007,431,592,626,610,413] else if v < 415 then [8,502,1004,96,927,406,414] else [32,431,592,576,608,415]

def coneChunk13 (v : ℕ) : List ℕ := if v < 432 then if v < 424 then if v < 420 then if v < 418 then if v < 417 then [1008,416] else [4,603,890,602,606,417] else if v < 419 then [2,1008,416,418] else [431,1004,12,1011,419] else if v < 422 then if v < 421 then [] else [890,133,421] else if v < 423 then [2,422] else [183,7,423] else if v < 428 then if v < 426 then if v < 425 then [431,1008,1016,424] else [431,502,6,1017,425] else if v < 427 then [431,1008,1016,1018,426] else [431,4,1019,427] else if v < 430 then if v < 429 then [8,428] else [909,13,429] else if v < 431 then [890,10,430] else [431] else if v < 440 then if v < 436 then if v < 434 then if v < 433 then [603,584,591,432] else [502,6,603,584,590,433] else if v < 435 then [1008,1010,183,439,434] else [4,603,584,588,435] else if v < 438 then if v < 437 then [847,176,436] else [2,842,181,437] else if v < 439 then [183,50,438] else [183,439] else if v < 444 then if v < 442 then if v < 441 then [847,176,431,264,440] else [502,6,431,592,576,582,441] else if v < 443 then [847,176,431,890,298,442] else [4,431,592,576,580,443] else if v < 446 then if v < 445 then [8,847,176,184,444] else [2,431,592,576,578,445] else if v < 447 then [8,183,50,58,446] else [183,439,447]

def coneChunk14 (v : ℕ) : List ℕ := if v < 464 then if v < 456 then if v < 452 then if v < 450 then if v < 449 then [502,127,896,968,448] else [502,320,4,844,894,129,449] else if v < 451 then [847,66,127,896,384,450] else [64,431,127,1004,108,915,387,451] else if v < 454 then if v < 453 then [502,909,973,452] else [890,133,502,320,453] else if v < 455 then [502,909,973,975,454] else [890,133,847,502,326,455] else if v < 460 then if v < 458 then if v < 457 then [502,511,127,896,968,456] else [64,431,4,118,905,393,457] else if v < 459 then [2,502,511,127,896,968,456,458] else [64,431,127,36,987,395,459] else if v < 462 then if v < 461 then [909,388,127,72,460] else [64,909,431,397,461] else if v < 463 then [2,909,388,127,72,460,462] else [502,909,973,452,463] else if v < 472 then if v < 468 then if v < 466 then if v < 465 then [502,32,47,976,464] else [2,127,36,502,521,520,556,558,465] else if v < 467 then [502,127,36,987,466] else [127,36,502,521,520,556,467] else if v < 470 then if v < 469 then [502,431,34,989,468] else [431,34,502,521,520,554,469] else if v < 471 then [502,32,991,470] else [32,502,521,520,552,471] else if v < 476 then if v < 474 then if v < 473 then [8,502,32,47,976,464,472] else [502,511,2,127,36,38,985,473] else if v < 475 then [8,502,127,36,987,466,474] else [502,511,127,36,987,475] else if v < 478 then if v < 477 then [8,502,431,34,989,468,476] else [502,511,431,34,989,477] else if v < 479 then [8,502,32,991,470,478] else [502,32,991,470,479]

def coneChunk15 (v : ℕ) : List ℕ := if v < 496 then if v < 488 then if v < 484 then if v < 482 then if v < 481 then [1008,64,484,480] else [4,890,64,484,539,538,542,481] else if v < 483 then [847,66,1008,416,482] else [64,431,1004,12,1011,419,483] else if v < 486 then if v < 485 then [64,484] else [64,890,133,197,485] else if v < 487 then [847,66,486] else [847,183,247,71,487] else if v < 492 then if v < 490 then if v < 489 then [1008,416,127,72,488] else [64,431,502,6,1017,425,489] else if v < 491 then [2,1008,416,127,72,488,490] else [64,431,4,1019,427,491] else if v < 494 then if v < 493 then [127,72,492] else [127,909,973,77,493] else if v < 495 then [2,127,72,74,494] else [64,484,495] else if v < 504 then if v < 500 then if v < 498 then if v < 497 then [1008,502,496] else [502,6,521,520,526,497] else if v < 499 then [1008,416,498] else [4,502,521,520,524,499] else if v < 502 then if v < 501 then [1008,112,500] else [2,502,521,520,522,501] else if v < 503 then [502] else [183,439,503] else if v < 508 then if v < 506 then if v < 505 then [8,1008,502,496,504] else [502,511,6,1017,505] else if v < 507 then [431,1008,1016,424,506] else [431,4,1019,427,507] else if v < 510 then if v < 509 then [127,1008,1016,120,508] else [127,2,1021,125,509] else if v < 511 then [8,428,510] else [502,511]

def coneChunk16 (v : ℕ) : List ℕ := if v < 528 then if v < 520 then if v < 516 then if v < 514 then if v < 513 then [502,511,512] else [8,428,510,513] else if v < 515 then [2,502,511,512,514] else [127,1008,1016,120,508,515] else if v < 518 then if v < 517 then [4,502,511,512,516] else [431,1008,1016,424,506,517] else if v < 519 then [502,6,511,512,518] else [8,1008,502,496,504,519] else if v < 524 then if v < 522 then if v < 521 then [502,521,520] else [502,521] else if v < 523 then [2,502,521,520,522] else [1008,112,500,523] else if v < 526 then if v < 525 then [4,502,521,520,524] else [1008,416,498,525] else if v < 527 then [502,6,521,520,526] else [502,521,527] else if v < 536 then if v < 532 then if v < 530 then if v < 529 then [64,484,495,528] else [2,127,72,74,494,529] else if v < 531 then [127,909,973,77,493,530] else [127,72,492,531] else if v < 534 then if v < 533 then [4,64,484,495,528,532] else [2,1008,416,127,72,488,490,533] else if v < 535 then [502,6,64,484,495,528,534] else [1008,416,127,72,488,535] else if v < 540 then if v < 538 then if v < 537 then [847,183,247,71,487,536] else [847,66,486,537] else if v < 539 then [890,64,484,539,538] else [64,484,539] else if v < 542 then if v < 541 then [1004,12,64,484,495,528,540] else [847,66,1008,416,482,541] else if v < 543 then [4,890,64,484,539,538,542] else [64,484,539,543]

def coneChunk17 (v : ℕ) : List ℕ := if v < 560 then if v < 552 then if v < 548 then if v < 546 then if v < 545 then [32,502,511,512,544] else [32,8,428,510,513,545] else if v < 547 then [431,34,502,511,512,546] else [431,34,8,428,510,513,547] else if v < 550 then if v < 549 then [127,36,502,511,512,548] else [127,36,8,428,510,513,549] else if v < 551 then [2,127,36,502,511,512,548,550] else [8,502,32,47,976,464,472,551] else if v < 556 then if v < 554 then if v < 553 then [32,502,521,520,552] else [32,502,521,553] else if v < 555 then [431,34,502,521,520,554] else [502,521,431,34,555] else if v < 558 then if v < 557 then [127,36,502,521,520,556] else [502,521,127,36,557] else if v < 559 then [2,127,36,502,521,520,556,558] else [32,502,521,553,559] else if v < 568 then if v < 564 then if v < 562 then if v < 561 then [502,909,973,452,463,560] else [2,909,388,127,72,460,462,561] else if v < 563 then [64,909,431,397,461,562] else [909,388,127,72,460,563] else if v < 566 then if v < 565 then [127,36,64,484,495,528,564] else [2,502,511,127,896,968,456,458,565] else if v < 567 then [64,431,4,118,905,393,457,566] else [502,511,127,896,968,456,567] else if v < 572 then if v < 570 then if v < 569 then [890,847,502,326,697,568] else [502,909,973,975,454,569] else if v < 571 then [890,502,320,703,570] else [502,909,973,452,571] else if v < 574 then if v < 573 then [4,890,847,502,326,697,568,572] else [847,66,127,896,384,450,573] else if v < 575 then [4,890,502,320,703,570,574] else [502,127,896,968,448,575]

def coneChunk18 (v : ℕ) : List ℕ := if v < 592 then if v < 584 then if v < 580 then if v < 578 then if v < 577 then [431,592,576] else [8,183,50,58,446,577] else if v < 579 then [2,431,592,576,578] else [847,8,428,595,579] else if v < 582 then if v < 581 then [4,431,592,576,580] else [847,431,890,298,725,581] else if v < 583 then [502,6,431,592,576,582] else [847,431,264,759,583] else if v < 588 then if v < 586 then if v < 585 then [603,584] else [183,50,438,585] else if v < 587 then [603,2,842,586] else [603,847,587] else if v < 590 then if v < 589 then [4,603,584,588] else [909,13,603,584,589] else if v < 591 then [502,6,603,584,590] else [603,584,591] else if v < 600 then if v < 596 then if v < 594 then if v < 593 then [431,592] else [890,10,430,593] else if v < 595 then [909,13,429,594] else [8,428,595] else if v < 598 then if v < 597 then [4,431,592,596] else [431,1008,1016,1018,426,597] else if v < 599 then [431,592,502,6,598] else [431,1008,1016,424,599] else if v < 604 then if v < 602 then if v < 601 then [183,7,423,600] else [2,422,601] else if v < 603 then [603,890,602] else [603] else if v < 606 then if v < 605 then [431,592,1004,12,604] else [2,1008,416,418,605] else if v < 607 then [4,603,890,602,606] else [603,607]

def coneChunk19 (v : ℕ) : List ℕ := if v < 624 then if v < 616 then if v < 612 then if v < 610 then if v < 609 then [32,431,592,576,608] else [1004,96,8,428,510,513,609] else if v < 611 then [1004,1007,431,592,626,610] else [32,847,8,428,595,579,611] else if v < 614 then if v < 613 then [127,36,431,592,576,612] else [32,847,431,890,298,725,581,613] else if v < 615 then [2,127,36,431,592,576,612,614] else [32,847,431,264,759,583,615] else if v < 620 then if v < 618 then if v < 617 then [32,603,584,616] else [502,521,1004,96,617] else if v < 619 then [431,34,603,584,618] else [32,603,847,587,619] else if v < 622 then if v < 621 then [1004,603,635,639,620] else [502,521,127,1004,108,621] else if v < 623 then [2,1004,603,635,639,620,622] else [32,603,584,616,623] else if v < 632 then if v < 628 then if v < 626 then if v < 625 then [909,388,399,624] else [890,10,909,388,398,625] else if v < 627 then [431,592,626] else [8,428,595,627] else if v < 630 then if v < 629 then [431,592,127,36,628] else [890,10,127,896,384,394,629] else if v < 631 then [4,431,592,596,630] else [431,127,896,968,392,631] else if v < 636 then if v < 634 then if v < 633 then [1008,112,603,584,632] else [2,909,388,390,633] else if v < 635 then [603,584,634] else [603,635] else if v < 638 then if v < 637 then [431,592,127,1004,108,636] else [2,127,896,384,386,637] else if v < 639 then [4,603,584,588,638] else [603,635,639]

def coneChunk20 (v : ℕ) : List ℕ := if v < 656 then if v < 648 then if v < 644 then if v < 642 then if v < 641 then [256,370,383,640] else [4,431,264,268,382,641] else if v < 643 then [2,256,370,383,640,642] else [4,1008,112,431,264,376,380,643] else if v < 646 then if v < 645 then [431,603,859,267,379,644] else [431,264,378,645] else if v < 647 then [502,6,256,370,383,640,646] else [1008,112,431,264,376,647] else if v < 652 then if v < 650 then if v < 649 then [847,183,439,263,375,648] else [847,260,374,649] else if v < 651 then [890,10,256,370,383,640,650] else [1008,112,847,260,372,651] else if v < 654 then if v < 653 then [1004,256,370,653,652] else [256,370,653] else if v < 655 then [2,1004,256,370,653,652,654] else [256,370,653,655] else if v < 664 then if v < 660 then if v < 658 then if v < 657 then [32,502,320,352,367,656] else [2,256,127,1004,108,364,366,657] else if v < 659 then [32,909,13,502,320,333,365,658] else [256,127,1004,108,364,659] else if v < 662 then if v < 661 then [32,603,11,502,320,331,363,660] else [64,431,890,298,362,661] else if v < 663 then [32,502,511,521,841,329,361,662] else [32,502,511,328,360,663] else if v < 668 then if v < 666 then if v < 665 then [32,847,183,439,503,327,359,664] else [32,847,502,326,358,665] else if v < 667 then [32,502,320,890,133,5,325,357,666] else [502,127,36,876,356,667] else if v < 670 then if v < 669 then [32,502,320,1004,19,3,323,355,668] else [502,431,34,874,354,669] else if v < 671 then [1004,1022,32,502,320,352,671,670] else [32,502,320,352,671]

def coneChunk21 (v : ℕ) : List ℕ := if v < 688 then if v < 680 then if v < 676 then if v < 674 then if v < 673 then [502,603,859,338,351,672] else [4,603,82,431,264,346,350,673] else if v < 675 then [431,34,256,370,383,640,674] else [4,502,511,431,592,856,344,348,675] else if v < 678 then if v < 677 then [256,603,127,91,347,676] else [603,82,431,264,346,677] else if v < 679 then [256,127,2,422,601,89,345,678] else [502,511,431,592,856,344,679] else if v < 684 then if v < 682 then if v < 681 then [1004,847,502,326,697,680] else [502,603,859,863,342,681] else if v < 683 then [2,1004,847,502,326,697,680,682] else [847,260,431,592,80,340,683] else if v < 686 then if v < 685 then [1004,502,320,703,684] else [502,603,859,338,685] else if v < 687 then [2,1004,502,320,703,684,686] else [502,431,592,856,336,687] else if v < 696 then if v < 692 then if v < 690 then if v < 689 then [502,320,335,688] else [8,847,502,326,334,689] else if v < 691 then [909,13,502,320,333,690] else [4,502,511,328,332,691] else if v < 694 then if v < 693 then [603,11,502,320,331,692] else [2,502,511,328,330,693] else if v < 695 then [502,511,521,841,329,694] else [502,511,328,695] else if v < 700 then if v < 698 then if v < 697 then [847,183,439,503,327,696] else [847,502,326,697] else if v < 699 then [502,320,890,133,5,325,698] else [4,502,320,324,699] else if v < 702 then if v < 701 then [502,320,1004,19,3,323,700] else [2,502,320,322,701] else if v < 703 then [1004,1022,502,320,703,702] else [502,320,703]

def coneChunk22 (v : ℕ) : List ℕ := if v < 720 then if v < 712 then if v < 708 then if v < 706 then if v < 705 then [890,183,439,306,319,704] else [4,890,183,439,447,314,318,705] else if v < 707 then [847,66,256,370,383,640,706] else [4,431,264,847,176,48,312,316,707] else if v < 710 then if v < 709 then [1004,431,890,298,725,708] else [890,183,439,447,314,709] else if v < 711 then [2,1004,431,890,298,725,708,710] else [431,264,847,176,48,312,711] else if v < 716 then if v < 714 then if v < 713 then [256,183,127,55,311,712] else [183,50,847,260,310,713] else if v < 715 then [256,127,2,842,181,53,309,714] else [890,895,847,176,436,308,715] else if v < 718 then if v < 717 then [1004,890,288,735,716] else [890,183,439,306,717] else if v < 719 then [2,1004,890,288,735,716,718] else [890,847,176,436,304,719] else if v < 728 then if v < 724 then if v < 722 then if v < 721 then [890,288,303,720] else [4,431,890,298,302,721] else if v < 723 then [909,13,890,288,301,722] else [431,127,36,876,300,723] else if v < 726 then if v < 725 then [431,603,859,891,299,724] else [431,890,298,725] else if v < 727 then [890,288,502,521,9,297,726] else [431,32,872,296,727] else if v < 732 then if v < 730 then if v < 729 then [183,7,890,288,295,728] else [2,890,895,292,294,729] else if v < 731 then [890,895,133,421,293,730] else [890,895,292,731] else if v < 734 then if v < 733 then [890,288,1004,19,3,291,732] else [2,890,288,290,733] else if v < 735 then [1004,1022,890,288,735,734] else [890,288,735]

def coneChunk23 (v : ℕ) : List ℕ := if v < 752 then if v < 744 then if v < 740 then if v < 738 then if v < 737 then [1004,256,271,752,736] else [4,431,264,1004,19,18,282,286,737] else if v < 739 then [2,1004,256,271,752,736,738] else [1004,1007,4,431,264,268,755,739] else if v < 742 then if v < 741 then [1004,431,264,759,740] else [431,264,1004,19,18,282,741] else if v < 743 then [2,1004,431,264,759,740,742] else [1004,1007,431,264,759,743] else if v < 748 then if v < 746 then if v < 745 then [1004,847,260,763,744] else [847,260,1004,19,18,278,745] else if v < 747 then [2,1004,847,260,763,744,746] else [1004,1007,847,260,763,747] else if v < 750 then if v < 749 then [1004,256,767,748] else [256,1004,19,18,274,749] else if v < 751 then [2,1004,256,767,748,750] else [1004,256,767,748,751] else if v < 760 then if v < 756 then if v < 754 then if v < 753 then [256,271,752] else [431,502,6,846,270,753] else if v < 755 then [256,271,752,754] else [4,431,264,268,755] else if v < 758 then if v < 757 then [431,603,859,267,756] else [2,431,264,266,757] else if v < 759 then [431,502,521,841,265,758] else [431,264,759] else if v < 764 then if v < 762 then if v < 761 then [847,183,439,263,760] else [2,847,260,262,761] else if v < 763 then [847,890,133,421,261,762] else [847,260,763] else if v < 766 then if v < 765 then [256,1004,19,3,259,764] else [2,256,258,765] else if v < 767 then [1004,256,767,748,766] else [256,767]

def coneChunk24 (v : ℕ) : List ℕ := if v < 784 then if v < 776 then if v < 772 then if v < 770 then if v < 769 then [127,896,768] else [8,183,164,172,254,769] else if v < 771 then [2,127,896,768,770] else [847,127,1004,108,915,771] else if v < 774 then if v < 773 then [4,127,896,768,772] else [847,8,122,901,773] else if v < 775 then [502,6,127,896,768,774] else [847,127,72,951,775] else if v < 780 then if v < 778 then if v < 777 then [909,776] else [183,164,246,777] else if v < 779 then [2,909,776,778] else [909,911,603,859,779] else if v < 782 then if v < 781 then [909,4,844,780] else [909,847,781] else if v < 783 then [502,6,909,776,782] else [909,776,783] else if v < 792 then if v < 788 then if v < 786 then if v < 785 then [64,183,164,228,239,784] else [2,1004,183,247,255,236,238,785] else if v < 787 then [890,127,1004,108,915,786] else [1004,183,247,255,236,787] else if v < 790 then if v < 789 then [847,260,64,484,495,528,788] else [2,127,72,847,176,160,232,234,789] else if v < 791 then [4,890,127,1004,108,915,786,790] else [127,72,847,176,160,232,791] else if v < 796 then if v < 794 then if v < 793 then [64,183,431,167,231,792] else [847,66,183,164,230,793] else if v < 795 then [890,1004,96,927,794] else [64,183,164,228,795] else if v < 798 then if v < 797 then [64,431,4,844,179,163,227,796] else [1004,1007,847,176,242,226,797] else if v < 799 then [4,890,1004,96,927,794,798] else [64,847,176,160,224,799]

def coneChunk25 (v : ℕ) : List ℕ := if v < 816 then if v < 808 then if v < 804 then if v < 802 then if v < 801 then [32,127,896,768,800] else [890,288,8,428,510,513,801] else if v < 803 then [431,34,127,896,768,802] else [32,847,127,1004,108,915,771,803] else if v < 806 then if v < 805 then [890,895,127,896,932,804] else [32,847,8,122,901,773,805] else if v < 807 then [2,890,895,127,896,932,804,806] else [32,847,127,72,951,775,807] else if v < 812 then if v < 810 then if v < 809 then [32,909,776,808] else [502,521,890,288,809] else if v < 811 then [890,909,941,943,810] else [502,521,431,890,298,811] else if v < 814 then if v < 813 then [127,36,909,776,812] else [32,909,847,781,813] else if v < 815 then [2,127,36,909,776,812,814] else [32,909,776,808,815] else if v < 824 then if v < 820 then if v < 818 then if v < 817 then [890,64,79,944,816] else [2,127,72,890,133,132,204,206,817] else if v < 819 then [890,127,72,951,818] else [127,72,890,133,132,204,819] else if v < 822 then if v < 821 then [4,890,64,79,944,816,820] else [890,895,2,127,72,74,949,821] else if v < 823 then [4,890,127,72,951,818,822] else [890,895,127,72,951,823] else if v < 828 then if v < 826 then if v < 825 then [890,847,66,957,824] else [847,66,890,133,132,198,825] else if v < 827 then [890,64,959,826] else [64,890,133,132,196,827] else if v < 830 then if v < 829 then [4,890,847,66,957,824,828] else [890,895,847,66,957,829] else if v < 831 then [4,890,64,959,826,830] else [890,64,959,826,831]

def coneChunk26 (v : ℕ) : List ℕ := if v < 848 then if v < 840 then if v < 836 then if v < 834 then if v < 833 then [1008,832] else [8,183,502,182,190,833] else if v < 835 then [2,1008,832,834] else [847,1004,12,1011,835] else if v < 838 then if v < 837 then [4,1008,832,836] else [847,890,10,1013,837] else if v < 839 then [847,1008,1012,1014,838] else [847,8,1015,839] else if v < 844 then if v < 842 then if v < 841 then [] else [502,521,841] else if v < 843 then [2,842] else [603,11,843] else if v < 846 then if v < 845 then [4,844] else [909,13,845] else if v < 847 then [502,6,846] else [847] else if v < 856 then if v < 852 then if v < 850 then if v < 849 then [183,164,175,848] else [890,10,183,164,174,849] else if v < 851 then [1008,1010,603,859,850] else [8,183,164,172,851] else if v < 854 then if v < 853 then [431,592,847,260,852] else [890,10,847,176,160,170,853] else if v < 855 then [431,592,847,502,326,854] else [8,847,176,160,168,855] else if v < 860 then if v < 858 then if v < 857 then [431,592,856] else [2,422,601,857] else if v < 859 then [603,82,858] else [603,859] else if v < 862 then if v < 861 then [4,431,592,596,860] else [2,847,176,160,162,861] else if v < 863 then [4,603,82,86,862] else [603,859,863]

def coneChunk27 (v : ℕ) : List ℕ := if v < 880 then if v < 872 then if v < 868 then if v < 866 then if v < 865 then [1008,32,872,864] else [8,502,32,872,151,150,158,865] else if v < 867 then [431,34,1008,832,866] else [32,847,1004,12,1011,835,867] else if v < 870 then if v < 869 then [127,36,1008,832,868] else [32,847,890,10,1013,837,869] else if v < 871 then [2,127,36,1008,832,868,870] else [32,847,8,1015,839,871] else if v < 876 then if v < 874 then if v < 873 then [32,872] else [32,502,521,553,873] else if v < 875 then [431,34,874] else [431,603,635,43,875] else if v < 878 then if v < 877 then [127,36,876] else [127,909,941,45,877] else if v < 879 then [2,127,36,38,878] else [32,872,879] else if v < 888 then if v < 884 then if v < 882 then if v < 881 then [1008,890,880] else [890,10,133,132,142,881] else if v < 883 then [1008,832,882] else [8,890,133,132,140,883] else if v < 886 then if v < 885 then [4,1008,890,880,884] else [890,895,10,1013,885] else if v < 887 then [4,1008,832,836,886] else [847,8,1015,839,887] else if v < 892 then if v < 890 then if v < 889 then [1008,112,888] else [2,890,133,132,134,889] else if v < 891 then [890] else [603,859,891] else if v < 894 then if v < 893 then [127,1008,1012,116,892] else [127,2,1021,125,893] else if v < 895 then [4,844,894] else [890,895]

def coneChunk28 (v : ℕ) : List ℕ := if v < 912 then if v < 904 then if v < 900 then if v < 898 then if v < 897 then [127,896] else [1004,12,126,897] else if v < 899 then [2,127,896,898] else [127,1008,1016,1020,124,899] else if v < 902 then if v < 901 then [603,11,123,900] else [8,122,901] else if v < 903 then [127,896,502,6,902] else [127,1008,1016,120,903] else if v < 908 then if v < 906 then if v < 905 then [183,7,119,904] else [4,118,905] else if v < 907 then [127,896,890,10,906] else [127,1008,1012,116,907] else if v < 910 then if v < 909 then [909,1004,908] else [909] else if v < 911 then [2,909,1004,908,910] else [909,911] else if v < 920 then if v < 916 then if v < 914 then if v < 913 then [1004,96,111,912] else [2,127,1004,108,110,913] else if v < 915 then [127,909,973,1005,109,914] else [127,1004,108,915] else if v < 918 then if v < 917 then [603,11,1004,96,107,916] else [127,431,34,874,106,917] else if v < 919 then [1004,96,502,521,9,105,918] else [127,32,872,104,919] else if v < 924 then if v < 922 then if v < 921 then [183,7,1004,96,103,920] else [127,847,66,486,102,921] else if v < 923 then [1004,96,890,133,5,101,922] else [127,64,484,100,923] else if v < 926 then if v < 925 then [1004,1007,19,115,99,924] else [1004,1007,98,925] else if v < 927 then [1004,1022,96,927,926] else [1004,96,927]

def coneChunk29 (v : ℕ) : List ℕ := if v < 944 then if v < 936 then if v < 932 then if v < 930 then if v < 929 then [603,82,95,928] else [1004,12,603,82,94,929] else if v < 931 then [127,896,431,34,930] else [1004,12,431,592,80,92,931] else if v < 934 then if v < 933 then [127,896,932] else [8,122,901,933] else if v < 935 then [2,127,896,898,934] else [127,431,592,856,88,935] else if v < 940 then if v < 938 then if v < 937 then [1008,416,909,776,936] else [4,603,82,86,937] else if v < 939 then [127,896,431,890,298,938] else [4,431,592,80,84,939] else if v < 942 then if v < 941 then [909,776,940] else [909,941] else if v < 943 then [2,909,776,778,942] else [909,941,943] else if v < 952 then if v < 948 then if v < 946 then if v < 945 then [64,79,944] else [127,502,6,846,78,945] else if v < 947 then [127,909,973,77,946] else [127,4,844,76,947] else if v < 950 then if v < 949 then [64,79,944,948] else [2,127,72,74,949] else if v < 951 then [127,502,521,841,73,950] else [127,72,951] else if v < 956 then if v < 954 then if v < 953 then [847,183,247,71,952] else [4,847,66,70,953] else if v < 955 then [64,890,133,5,69,954] else [4,64,68,955] else if v < 958 then if v < 957 then [847,1004,19,115,67,956] else [847,66,957] else if v < 959 then [890,64,959,826,958] else [64,959]

def coneChunk30 (v : ℕ) : List ℕ := if v < 976 then if v < 968 then if v < 964 then if v < 962 then if v < 961 then [183,50,63,960] else [1004,12,183,50,62,961] else if v < 963 then [127,896,847,66,962] else [1004,12,847,176,48,60,963] else if v < 966 then if v < 965 then [1008,1012,909,973,964] else [8,183,50,58,965] else if v < 967 then [127,896,847,502,326,966] else [8,847,176,48,56,967] else if v < 972 then if v < 970 then if v < 969 then [127,896,968] else [4,118,905,969] else if v < 971 then [2,127,896,898,970] else [127,847,176,436,52,971] else if v < 974 then if v < 973 then [909,388,972] else [909,973] else if v < 975 then [2,909,388,390,974] else [909,973,975] else if v < 984 then if v < 980 then if v < 978 then if v < 977 then [32,47,976] else [127,890,10,430,46,977] else if v < 979 then [127,909,941,45,978] else [127,8,428,44,979] else if v < 982 then if v < 981 then [431,603,635,43,980] else [431,8,122,42,981] else if v < 983 then [32,502,521,9,41,982] else [8,32,40,983] else if v < 988 then if v < 986 then if v < 985 then [32,47,976,984] else [2,127,36,38,985] else if v < 987 then [127,890,133,421,37,986] else [127,36,987] else if v < 990 then if v < 989 then [431,1004,19,115,35,988] else [431,34,989] else if v < 991 then [502,32,991,470,990] else [32,991]

def coneChunk31 (v : ℕ) : List ℕ := if v < 1008 then if v < 1000 then if v < 996 then if v < 994 then if v < 993 then [1008,1004,992] else [1004,12,19,18,30,993] else if v < 995 then [2,1008,1004,992,994] else [1004,1007,12,1011,995] else if v < 998 then if v < 997 then [1008,832,996] else [8,1004,19,18,26,997] else if v < 999 then [2,1008,832,834,998] else [847,8,1015,839,999] else if v < 1004 then if v < 1002 then if v < 1001 then [1008,416,1000] else [4,1004,19,18,22,1001] else if v < 1003 then [2,1008,416,418,1002] else [431,4,1019,427,1003] else if v < 1006 then if v < 1005 then [1004] else [909,973,1005] else if v < 1007 then [2,842,1006] else [1004,1007] else if v < 1016 then if v < 1012 then if v < 1010 then if v < 1009 then [1008] else [1004,1022,14,1009] else if v < 1011 then [1008,1010] else [1004,12,1011] else if v < 1014 then if v < 1013 then [1008,1012] else [890,10,1013] else if v < 1015 then [1008,1012,1014] else [8,1015] else if v < 1020 then if v < 1018 then if v < 1017 then [1008,1016] else [502,6,1017] else if v < 1019 then [1008,1016,1018] else [4,1019] else if v < 1022 then if v < 1021 then [1008,1016,1020] else [2,1021] else if v < 1023 then [1004,1022] else []

def coneAt (v : ℕ) : List ℕ := if v < 512 then if v < 256 then if v < 128 then if v < 64 then if v < 32 then coneChunk0 v else coneChunk1 v else if v < 96 then coneChunk2 v else coneChunk3 v else if v < 192 then if v < 160 then coneChunk4 v else coneChunk5 v else if v < 224 then coneChunk6 v else coneChunk7 v else if v < 384 then if v < 320 then if v < 288 then coneChunk8 v else coneChunk9 v else if v < 352 then coneChunk10 v else coneChunk11 v else if v < 448 then if v < 416 then coneChunk12 v else coneChunk13 v else if v < 480 then coneChunk14 v else coneChunk15 v else if v < 768 then if v < 640 then if v < 576 then if v < 544 then coneChunk16 v else coneChunk17 v else if v < 608 then coneChunk18 v else coneChunk19 v else if v < 704 then if v < 672 then coneChunk20 v else coneChunk21 v else if v < 736 then coneChunk22 v else coneChunk23 v else if v < 896 then if v < 832 then if v < 800 then coneChunk24 v else coneChunk25 v else if v < 864 then coneChunk26 v else coneChunk27 v else if v < 960 then if v < 928 then coneChunk28 v else coneChunk29 v else if v < 992 then coneChunk30 v else coneChunk31 v

def isConst4 (v : ℕ) : Bool := v == 0 || v == 1023

def prunedAt (k : ℕ) (ws : List ℕ) (rs : List ℕ) : Bool :=
  let vs := ws.map (bitProject rs)
  let burnt := vs.countP isConst4
  let budget := 7 + burnt
  if k > budget then false else
    (vs.flatMap coneAt).eraseDups.length + k ≤ budget

def projectionCheck (k : ℕ) (ws : List ℕ) : Bool :=
  !(projections.any (prunedAt k ws))

theorem bpAnd (rs : List ℕ) (a b : ℕ) :
    bitProject rs (a &&& b) = bitProject rs a &&& bitProject rs b := by
  induction rs with
  | nil => simp [bitProject]
  | cons r rs ih => simp [bitProject, Nat.testBit_and, ih]

theorem bpOr (rs : List ℕ) (a b : ℕ) :
    bitProject rs (a ||| b) = bitProject rs a ||| bitProject rs b := by
  induction rs with
  | nil => simp [bitProject]
  | cons r rs ih => simp [bitProject, Nat.testBit_or, ih]

theorem bpXor (rs : List ℕ) (a b : ℕ) :
    bitProject rs (a ^^^ b) = bitProject rs a ^^^ bitProject rs b := by
  induction rs with
  | nil => simp [bitProject]
  | cons r rs ih => simp [bitProject, Nat.testBit_xor, ih]

theorem bpBound (rs : List ℕ) (a : ℕ) : bitProject rs a < 2 ^ rs.length := by
  induction rs with
  | nil => simp [bitProject]
  | cons r rs ih =>
    simp only [bitProject, List.length_cons, pow_succ]
    cases h : a.testBit r <;> simp [Nat.bit] <;> omega

theorem bpFacts {rs : List ℕ} (hr : rs ∈ projections) :
    rs.length = 10 ∧ bitProject rs 32767 = 1023 ∧
    (bitProject rs 4913 = 153 ∨ bitProject rs 4913 = 217 ∨ bitProject rs 4913 = 657) := by
  unfold projections at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem fourFullOps {v : ℕ} (h : v < 1024) :
    1023 &&& v = v ∧ 1023 ||| v = 1023 ∧ v &&& 1023 = v ∧ v ||| 1023 = 1023 := by
  have all : ∀ w : Fin 1024, 1023 &&& w.val = w.val ∧ 1023 ||| w.val = 1023 ∧
      w.val &&& 1023 = w.val ∧ w.val ||| 1023 = 1023 := by decide +kernel
  exact all ⟨v,h⟩

theorem constant4eq {v : ℕ} : isConst4 v = true ↔ v = 0 ∨ v = 1023 := by simp [isConst4]

theorem bburn {a b z : ℕ} (hz : z ∈ bop a b) :
    isConst4 a = true → isConst4 b = true → isConst4 z = true := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  intro ha hb
  rcases constant4eq.mp ha with rfl | rfl <;> rcases constant4eq.mp hb with rfl | rfl <;>
    rcases hz with rfl | rfl <;> decide

theorem bcheap {a b z : ℕ} (ha : a < 1024) (hb : b < 1024) (hz : z ∈ bop a b)
    (hc : isConst4 a = true ∨ isConst4 b = true ∨ a = b) :
    z ∈ insert a (insert b ({0,1023} : Finset ℕ)) := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  have ⟨ha1,ha2,ha3,ha4⟩ := fourFullOps ha
  have ⟨hb1,hb2,hb3,hb4⟩ := fourFullOps hb
  rcases hc with ca | cb | rfl
  · rcases constant4eq.mp ca with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all
  · rcases constant4eq.mp cb with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all
  · rcases hz with rfl | rfl <;> simp

theorem bpBin (rs : List ℕ) (hr : rs ∈ projections) (a b z : ℕ) (hz : z ∈ bop a b) :
    bitProject rs z ∈ bop (bitProject rs a) (bitProject rs b) ∧
    (isConst4 (bitProject rs a) = true → isConst4 (bitProject rs b) = true →
      isConst4 (bitProject rs z) = true) ∧
    ((isConst4 (bitProject rs a) = true ∨ isConst4 (bitProject rs b) = true ∨
      bitProject rs a = bitProject rs b) →
      bitProject rs z ∈ insert (bitProject rs a) (insert (bitProject rs b) ({0,1023} : Finset ℕ))) := by
  have hm : bitProject rs z ∈ bop (bitProject rs a) (bitProject rs b) := by
    simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inl (bpAnd ..)
    · exact Or.inr (bpOr ..)
  have br : ∀ x, bitProject rs x < 1024 := fun x => by simpa [(bpFacts hr).1] using bpBound rs x
  exact ⟨hm,bburn hm,bcheap (br a) (br b) hm⟩

theorem bpUnary (rs : List ℕ) (hr : rs ∈ projections) (a z : ℕ) (hz : z ∈ uop 32767 a) :
    bitProject rs z ∈ uop 1023 (bitProject rs a) ∧
    (isConst4 (bitProject rs a) = true → bitProject rs z ∈ ({0,1023} : Finset ℕ)) := by
  simp only [uop,Finset.mem_singleton] at hz ⊢
  rw [hz,bpXor,(bpFacts hr).2.1]
  refine ⟨rfl,?_⟩
  intro h
  rcases constant4eq.mp h with he | he <;> rw [he] <;> decide +kernel

def recChunk0 (v : ℕ) : ℕ × ℕ := if v < 16 then if v < 8 then if v < 4 then if v < 2 then if v < 1 then (0,0) else (1022,1022) else if v < 3 then (15,114) else (15,19) else if v < 6 then if v < 5 then (15,420) else (15,133) else if v < 7 then (15,502) else (15,183) else if v < 12 then if v < 10 then if v < 9 then (15,840) else (15,521) else if v < 11 then (15,890) else (15,603) else if v < 14 then if v < 13 then (15,1004) else (15,909) else if v < 15 then (15,1022) else (0,0) else if v < 24 then if v < 20 then if v < 18 then if v < 17 then (1007,1007) else (1006,1006) else if v < 19 then (114,19) else (1004,1004) else if v < 22 then if v < 21 then (4,16) else (1002,1002) else if v < 23 then (4,18) else (1000,1000) else if v < 28 then if v < 26 then if v < 25 then (8,16) else (998,998) else if v < 27 then (8,18) else (996,996) else if v < 30 then if v < 29 then (12,16) else (994,994) else if v < 31 then (12,18) else (15,19)

def recChunk1 (v : ℕ) : ℕ × ℕ := if v < 48 then if v < 40 then if v < 36 then if v < 34 then if v < 33 then (114,420) else (32,1) else if v < 35 then (114,431) else (431,115) else if v < 38 then if v < 37 then (420,127) else (127,421) else if v < 39 then (2,36) else (183,47) else if v < 44 then if v < 42 then if v < 41 then (8,32) else (32,9) else if v < 43 then (431,122) else (431,635) else if v < 46 then if v < 45 then (127,428) else (127,941) else if v < 47 then (127,430) else (15,32) else if v < 56 then if v < 52 then if v < 50 then if v < 49 then (114,176) else (974,974) else if v < 51 then (114,183) else (972,972) else if v < 54 then if v < 53 then (127,436) else (127,181) else if v < 55 then (183,118) else (183,127) else if v < 60 then if v < 58 then if v < 57 then (8,48) else (127,697) else if v < 59 then (8,50) else (11,50) else if v < 62 then if v < 61 then (12,48) else (127,957) else if v < 63 then (12,50) else (15,50)

def recChunk2 (v : ℕ) : ℕ × ℕ := if v < 80 then if v < 72 then if v < 68 then if v < 66 then if v < 65 then (114,840) else (64,1) else if v < 67 then (114,847) else (847,115) else if v < 70 then if v < 69 then (4,64) else (64,5) else if v < 71 then (4,66) else (847,247) else if v < 76 then if v < 74 then if v < 73 then (840,127) else (127,841) else if v < 75 then (2,72) else (603,79) else if v < 78 then if v < 77 then (127,844) else (127,973) else if v < 79 then (127,846) else (15,64) else if v < 88 then if v < 84 then if v < 82 then if v < 81 then (114,592) else (942,942) else if v < 83 then (114,603) else (940,940) else if v < 86 then if v < 85 then (4,80) else (127,725) else if v < 87 then (4,82) else (607,247) else if v < 92 then if v < 90 then if v < 89 then (127,856) else (127,601) else if v < 91 then (603,122) else (603,127) else if v < 94 then if v < 93 then (12,80) else (127,989) else if v < 95 then (12,82) else (15,82)

def recChunk3 (v : ℕ) : ℕ × ℕ := if v < 112 then if v < 104 then if v < 100 then if v < 98 then if v < 97 then (114,1004) else (96,1) else if v < 99 then (114,1007) else (1007,115) else if v < 102 then if v < 101 then (127,484) else (96,5) else if v < 103 then (127,486) else (7,96) else if v < 108 then if v < 106 then if v < 105 then (127,872) else (96,9) else if v < 107 then (127,874) else (11,96) else if v < 110 then if v < 109 then (127,1004) else (127,1005) else if v < 111 then (2,108) else (15,96) else if v < 120 then if v < 116 then if v < 114 then if v < 113 then (114,1008) else (910,910) else if v < 115 then (0,0) else (114,19) else if v < 118 then if v < 117 then (127,1012) else (127,1013) else if v < 119 then (114,4) else (114,7) else if v < 124 then if v < 122 then if v < 121 then (127,1016) else (127,1017) else if v < 123 then (114,8) else (114,11) else if v < 126 then if v < 125 then (127,1020) else (127,1021) else if v < 127 then (114,12) else (15,114)

def recChunk4 (v : ℕ) : ℕ × ℕ := if v < 144 then if v < 136 then if v < 132 then if v < 130 then if v < 129 then (895,895) else (894,894) else if v < 131 then (2,128) else (892,892) else if v < 134 then if v < 133 then (420,133) else (890,890) else if v < 135 then (2,132) else (888,888) else if v < 140 then if v < 138 then if v < 137 then (8,128) else (886,886) else if v < 139 then (10,128) else (884,884) else if v < 142 then if v < 141 then (8,132) else (882,882) else if v < 143 then (10,132) else (15,133) else if v < 152 then if v < 148 then if v < 146 then if v < 145 then (879,879) else (878,878) else if v < 147 then (877,877) else (876,876) else if v < 150 then if v < 149 then (875,875) else (874,874) else if v < 151 then (502,151) else (872,872) else if v < 156 then if v < 154 then if v < 153 then (8,144) else (870,870) else if v < 155 then (10,144) else (868,868) else if v < 158 then if v < 157 then (12,144) else (866,866) else if v < 159 then (8,150) else (15,151)

def recChunk5 (v : ℕ) : ℕ × ℕ := if v < 176 then if v < 168 then if v < 164 then if v < 162 then if v < 161 then (420,176) else (862,862) else if v < 163 then (2,160) else (431,179) else if v < 166 then if v < 165 then (420,183) else (858,858) else if v < 167 then (183,422) else (183,431) else if v < 172 then if v < 170 then if v < 169 then (8,160) else (431,697) else if v < 171 then (10,160) else (431,763) else if v < 174 then if v < 173 then (8,164) else (13,164) else if v < 175 then (10,164) else (15,164) else if v < 184 then if v < 180 then if v < 178 then if v < 177 then (847,847) else (846,846) else if v < 179 then (845,845) else (844,844) else if v < 182 then if v < 181 then (843,843) else (842,842) else if v < 183 then (183,502) else (840,840) else if v < 188 then if v < 186 then if v < 185 then (8,176) else (838,838) else if v < 187 then (176,10) else (836,836) else if v < 190 then if v < 189 then (176,12) else (834,834) else if v < 191 then (8,182) else (15,183)

def recChunk6 (v : ℕ) : ℕ × ℕ := if v < 208 then if v < 200 then if v < 196 then if v < 194 then if v < 193 then (64,128) else (64,129) else if v < 195 then (66,128) else (66,129) else if v < 198 then if v < 197 then (64,132) else (64,133) else if v < 199 then (66,132) else (133,66) else if v < 204 then if v < 202 then if v < 201 then (72,128) else (72,129) else if v < 203 then (2,200) else (820,820) else if v < 206 then if v < 205 then (72,132) else (133,72) else if v < 207 then (2,204) else (15,197) else if v < 216 then if v < 212 then if v < 210 then if v < 209 then (815,815) else (814,814) else if v < 211 then (813,813) else (812,812) else if v < 214 then if v < 213 then (502,725) else (810,810) else if v < 215 then (502,735) else (808,808) else if v < 220 then if v < 218 then if v < 217 then (72,144) else (806,806) else if v < 219 then (805,805) else (804,804) else if v < 222 then if v < 221 then (8,212) else (802,802) else if v < 223 then (8,214) else (800,800)

def recChunk7 (v : ℕ) : ℕ × ℕ := if v < 240 then if v < 232 then if v < 228 then if v < 226 then if v < 225 then (64,160) else (96,129) else if v < 227 then (1007,242) else (64,163) else if v < 230 then if v < 229 then (64,164) else (133,96) else if v < 231 then (66,164) else (64,167) else if v < 236 then if v < 234 then if v < 233 then (72,160) else (64,169) else if v < 235 then (2,232) else (64,171) else if v < 238 then if v < 237 then (1004,255) else (133,108) else if v < 239 then (2,236) else (15,228) else if v < 248 then if v < 244 then if v < 242 then if v < 241 then (783,783) else (782,782) else if v < 243 then (114,176) else (114,179) else if v < 246 then if v < 245 then (112,164) else (778,778) else if v < 247 then (114,164) else (114,183) else if v < 252 then if v < 250 then if v < 249 then (176,72) else (774,774) else if v < 251 then (114,184) else (772,772) else if v < 254 then if v < 253 then (176,108) else (770,770) else if v < 255 then (114,172) else (15,247)

def recChunk8 (v : ℕ) : ℕ × ℕ := if v < 272 then if v < 264 then if v < 260 then if v < 258 then if v < 257 then (420,840) else (256,1) else if v < 259 then (2,256) else (256,3) else if v < 262 then if v < 261 then (420,847) else (847,421) else if v < 263 then (2,260) else (847,439) else if v < 268 then if v < 266 then if v < 265 then (840,431) else (431,841) else if v < 267 then (2,264) else (431,859) else if v < 270 then if v < 269 then (4,264) else (909,271) else if v < 271 then (431,846) else (15,256) else if v < 280 then if v < 276 then if v < 274 then if v < 273 then (256,16) else (256,17) else if v < 275 then (256,18) else (256,19) else if v < 278 then if v < 277 then (260,16) else (260,17) else if v < 279 then (260,18) else (19,260) else if v < 284 then if v < 282 then if v < 281 then (264,16) else (264,17) else if v < 283 then (264,18) else (19,264) else if v < 286 then if v < 285 then (4,280) else (738,738) else if v < 287 then (4,282) else (15,275)

def recChunk9 (v : ℕ) : ℕ × ℕ := if v < 304 then if v < 296 then if v < 292 then if v < 290 then if v < 289 then (420,890) else (288,1) else if v < 291 then (2,288) else (288,3) else if v < 294 then if v < 293 then (420,895) else (895,421) else if v < 295 then (2,292) else (7,288) else if v < 300 then if v < 298 then if v < 297 then (431,872) else (288,9) else if v < 299 then (431,890) else (431,891) else if v < 302 then if v < 301 then (431,876) else (13,288) else if v < 303 then (4,298) else (15,288) else if v < 312 then if v < 308 then if v < 306 then if v < 305 then (890,436) else (288,17) else if v < 307 then (890,439) else (19,288) else if v < 310 then if v < 309 then (895,436) else (256,53) else if v < 311 then (50,260) else (256,55) else if v < 316 then if v < 314 then if v < 313 then (264,48) else (256,57) else if v < 315 then (890,447) else (19,298) else if v < 318 then if v < 317 then (4,312) else (256,61) else if v < 319 then (4,314) else (15,306)

def recChunk10 (v : ℕ) : ℕ × ℕ := if v < 336 then if v < 328 then if v < 324 then if v < 322 then if v < 321 then (840,502) else (320,1) else if v < 323 then (2,320) else (320,3) else if v < 326 then if v < 325 then (4,320) else (320,5) else if v < 327 then (847,502) else (847,503) else if v < 332 then if v < 330 then if v < 329 then (840,511) else (511,841) else if v < 331 then (2,328) else (11,320) else if v < 334 then if v < 333 then (4,328) else (13,320) else if v < 335 then (8,326) else (15,320) else if v < 344 then if v < 340 then if v < 338 then if v < 337 then (502,856) else (320,17) else if v < 339 then (502,859) else (19,320) else if v < 342 then if v < 341 then (260,80) else (256,85) else if v < 343 then (502,863) else (19,326) else if v < 348 then if v < 346 then if v < 345 then (511,856) else (256,89) else if v < 347 then (82,264) else (256,91) else if v < 350 then if v < 349 then (4,344) else (256,93) else if v < 351 then (4,346) else (15,338)

def recChunk11 (v : ℕ) : ℕ × ℕ := if v < 368 then if v < 360 then if v < 356 then if v < 354 then if v < 353 then (32,320) else (32,321) else if v < 355 then (502,874) else (32,323) else if v < 358 then if v < 357 then (502,876) else (32,325) else if v < 359 then (32,326) else (32,327) else if v < 364 then if v < 362 then if v < 361 then (32,328) else (32,329) else if v < 363 then (64,298) else (32,331) else if v < 366 then if v < 365 then (256,108) else (32,333) else if v < 367 then (2,364) else (15,352) else if v < 376 then if v < 372 then if v < 370 then if v < 369 then (1008,370) else (654,654) else if v < 371 then (114,256) else (114,275) else if v < 374 then if v < 373 then (112,260) else (256,117) else if v < 375 then (114,260) else (114,263) else if v < 380 then if v < 378 then if v < 377 then (112,264) else (256,121) else if v < 379 then (114,264) else (114,267) else if v < 382 then if v < 381 then (4,376) else (256,125) else if v < 383 then (114,268) else (15,370)

def recChunk12 (v : ℕ) : ℕ × ℕ := if v < 400 then if v < 392 then if v < 388 then if v < 386 then if v < 385 then (420,896) else (638,638) else if v < 387 then (2,384) else (431,915) else if v < 390 then if v < 389 then (420,909) else (634,634) else if v < 391 then (2,388) else (911,439) else if v < 396 then if v < 394 then if v < 393 then (431,968) else (431,905) else if v < 395 then (10,384) else (431,987) else if v < 398 then if v < 397 then (909,428) else (909,431) else if v < 399 then (10,388) else (15,388) else if v < 408 then if v < 404 then if v < 402 then if v < 401 then (623,623) else (622,622) else if v < 403 then (502,915) else (620,620) else if v < 406 then if v < 405 then (619,619) else (618,618) else if v < 407 then (502,927) else (616,616) else if v < 412 then if v < 410 then if v < 409 then (264,144) else (614,614) else if v < 411 then (8,402) else (612,612) else if v < 414 then if v < 413 then (611,611) else (610,610) else if v < 415 then (8,406) else (608,608)

def recChunk13 (v : ℕ) : ℕ × ℕ := if v < 432 then if v < 424 then if v < 420 then if v < 418 then if v < 417 then (420,1008) else (606,606) else if v < 419 then (2,416) else (431,1011) else if v < 422 then if v < 421 then (0,0) else (420,133) else if v < 423 then (420,2) else (420,7) else if v < 428 then if v < 426 then if v < 425 then (431,1016) else (431,1017) else if v < 427 then (431,1018) else (431,1019) else if v < 430 then if v < 429 then (420,8) else (420,13) else if v < 431 then (420,10) else (15,420) else if v < 440 then if v < 436 then if v < 434 then if v < 433 then (591,591) else (590,590) else if v < 435 then (1010,439) else (588,588) else if v < 438 then if v < 437 then (420,176) else (420,181) else if v < 439 then (420,50) else (420,183) else if v < 444 then if v < 442 then if v < 441 then (176,264) else (582,582) else if v < 443 then (176,298) else (580,580) else if v < 446 then if v < 445 then (420,184) else (578,578) else if v < 447 then (420,58) else (15,439)

def recChunk14 (v : ℕ) : ℕ × ℕ := if v < 464 then if v < 456 then if v < 452 then if v < 450 then if v < 449 then (502,968) else (320,129) else if v < 451 then (66,384) else (64,387) else if v < 454 then if v < 453 then (502,973) else (133,320) else if v < 455 then (502,975) else (133,326) else if v < 460 then if v < 458 then if v < 457 then (511,968) else (64,393) else if v < 459 then (2,456) else (64,395) else if v < 462 then if v < 461 then (388,72) else (64,397) else if v < 463 then (2,460) else (15,452) else if v < 472 then if v < 468 then if v < 466 then if v < 465 then (502,976) else (558,558) else if v < 467 then (502,987) else (556,556) else if v < 470 then if v < 469 then (502,989) else (554,554) else if v < 471 then (502,991) else (552,552) else if v < 476 then if v < 474 then if v < 473 then (8,464) else (511,985) else if v < 475 then (8,466) else (511,987) else if v < 478 then if v < 477 then (8,468) else (511,989) else if v < 479 then (8,470) else (15,470)

def recChunk15 (v : ℕ) : ℕ × ℕ := if v < 496 then if v < 488 then if v < 484 then if v < 482 then if v < 481 then (1008,484) else (542,542) else if v < 483 then (66,416) else (64,419) else if v < 486 then if v < 485 then (420,64) else (420,197) else if v < 487 then (420,66) else (420,71) else if v < 492 then if v < 490 then if v < 489 then (416,72) else (64,425) else if v < 491 then (2,488) else (64,427) else if v < 494 then if v < 493 then (420,72) else (420,77) else if v < 495 then (420,74) else (15,484) else if v < 504 then if v < 500 then if v < 498 then if v < 497 then (1008,502) else (526,526) else if v < 499 then (114,416) else (524,524) else if v < 502 then if v < 501 then (420,112) else (522,522) else if v < 503 then (114,420) else (114,439) else if v < 508 then if v < 506 then if v < 505 then (8,496) else (511,1017) else if v < 507 then (114,424) else (114,427) else if v < 510 then if v < 509 then (420,120) else (420,125) else if v < 511 then (114,428) else (15,502)

def recChunk16 (v : ℕ) : ℕ × ℕ := if v < 528 then if v < 520 then if v < 516 then if v < 514 then if v < 513 then (511,511) else (510,510) else if v < 515 then (2,512) else (508,508) else if v < 518 then if v < 517 then (4,512) else (506,506) else if v < 519 then (6,512) else (504,504) else if v < 524 then if v < 522 then if v < 521 then (840,521) else (502,502) else if v < 523 then (2,520) else (500,500) else if v < 526 then if v < 525 then (4,520) else (498,498) else if v < 527 then (6,520) else (15,521) else if v < 536 then if v < 532 then if v < 530 then if v < 529 then (495,495) else (494,494) else if v < 531 then (493,493) else (492,492) else if v < 534 then if v < 533 then (4,528) else (490,490) else if v < 535 then (6,528) else (488,488) else if v < 540 then if v < 538 then if v < 537 then (487,487) else (486,486) else if v < 539 then (890,539) else (484,484) else if v < 542 then if v < 541 then (12,528) else (482,482) else if v < 543 then (4,538) else (15,539)

def recChunk17 (v : ℕ) : ℕ × ℕ := if v < 560 then if v < 552 then if v < 548 then if v < 546 then if v < 545 then (32,512) else (32,513) else if v < 547 then (34,512) else (34,513) else if v < 550 then if v < 549 then (36,512) else (36,513) else if v < 551 then (2,548) else (472,472) else if v < 556 then if v < 554 then if v < 553 then (32,520) else (32,521) else if v < 555 then (34,520) else (521,34) else if v < 558 then if v < 557 then (36,520) else (521,36) else if v < 559 then (2,556) else (15,553) else if v < 568 then if v < 564 then if v < 562 then if v < 561 then (463,463) else (462,462) else if v < 563 then (461,461) else (460,460) else if v < 566 then if v < 565 then (36,528) else (458,458) else if v < 567 then (457,457) else (456,456) else if v < 572 then if v < 570 then if v < 569 then (890,697) else (454,454) else if v < 571 then (890,703) else (452,452) else if v < 574 then if v < 573 then (4,568) else (450,450) else if v < 575 then (4,570) else (448,448)

def recChunk18 (v : ℕ) : ℕ × ℕ := if v < 592 then if v < 584 then if v < 580 then if v < 578 then if v < 577 then (840,592) else (446,446) else if v < 579 then (2,576) else (847,595) else if v < 582 then if v < 581 then (4,576) else (847,725) else if v < 583 then (6,576) else (847,759) else if v < 588 then if v < 586 then if v < 585 then (840,603) else (438,438) else if v < 587 then (603,842) else (603,847) else if v < 590 then if v < 589 then (4,584) else (13,584) else if v < 591 then (6,584) else (15,584) else if v < 600 then if v < 596 then if v < 594 then if v < 593 then (431,431) else (430,430) else if v < 595 then (429,429) else (428,428) else if v < 598 then if v < 597 then (4,592) else (426,426) else if v < 599 then (592,6) else (424,424) else if v < 604 then if v < 602 then if v < 601 then (423,423) else (422,422) else if v < 603 then (603,890) else (420,420) else if v < 606 then if v < 605 then (592,12) else (418,418) else if v < 607 then (4,602) else (15,603)

def recChunk19 (v : ℕ) : ℕ × ℕ := if v < 624 then if v < 616 then if v < 612 then if v < 610 then if v < 609 then (32,576) else (96,513) else if v < 611 then (1007,626) else (32,579) else if v < 614 then if v < 613 then (36,576) else (32,581) else if v < 615 then (2,612) else (32,583) else if v < 620 then if v < 618 then if v < 617 then (32,584) else (521,96) else if v < 619 then (34,584) else (32,587) else if v < 622 then if v < 621 then (1004,639) else (521,108) else if v < 623 then (2,620) else (15,616) else if v < 632 then if v < 628 then if v < 626 then if v < 625 then (399,399) else (398,398) else if v < 627 then (114,592) else (114,595) else if v < 630 then if v < 629 then (592,36) else (394,394) else if v < 631 then (114,596) else (392,392) else if v < 636 then if v < 634 then if v < 633 then (112,584) else (390,390) else if v < 635 then (114,584) else (114,603) else if v < 638 then if v < 637 then (592,108) else (386,386) else if v < 639 then (114,588) else (15,635)

def recChunk20 (v : ℕ) : ℕ × ℕ := if v < 656 then if v < 648 then if v < 644 then if v < 642 then if v < 641 then (383,383) else (382,382) else if v < 643 then (2,640) else (380,380) else if v < 646 then if v < 645 then (379,379) else (378,378) else if v < 647 then (6,640) else (376,376) else if v < 652 then if v < 650 then if v < 649 then (375,375) else (374,374) else if v < 651 then (10,640) else (372,372) else if v < 654 then if v < 653 then (1004,653) else (370,370) else if v < 655 then (2,652) else (15,653) else if v < 664 then if v < 660 then if v < 658 then if v < 657 then (367,367) else (366,366) else if v < 659 then (365,365) else (364,364) else if v < 662 then if v < 661 then (363,363) else (362,362) else if v < 663 then (361,361) else (360,360) else if v < 668 then if v < 666 then if v < 665 then (359,359) else (358,358) else if v < 667 then (357,357) else (356,356) else if v < 670 then if v < 669 then (355,355) else (354,354) else if v < 671 then (1022,671) else (352,352)

def recChunk21 (v : ℕ) : ℕ × ℕ := if v < 688 then if v < 680 then if v < 676 then if v < 674 then if v < 673 then (351,351) else (350,350) else if v < 675 then (34,640) else (348,348) else if v < 678 then if v < 677 then (347,347) else (346,346) else if v < 679 then (345,345) else (344,344) else if v < 684 then if v < 682 then if v < 681 then (1004,697) else (342,342) else if v < 683 then (2,680) else (340,340) else if v < 686 then if v < 685 then (1004,703) else (338,338) else if v < 687 then (2,684) else (336,336) else if v < 696 then if v < 692 then if v < 690 then if v < 689 then (335,335) else (334,334) else if v < 691 then (333,333) else (332,332) else if v < 694 then if v < 693 then (331,331) else (330,330) else if v < 695 then (329,329) else (328,328) else if v < 700 then if v < 698 then if v < 697 then (327,327) else (326,326) else if v < 699 then (325,325) else (324,324) else if v < 702 then if v < 701 then (323,323) else (322,322) else if v < 703 then (1022,703) else (320,320)

def recChunk22 (v : ℕ) : ℕ × ℕ := if v < 720 then if v < 712 then if v < 708 then if v < 706 then if v < 705 then (319,319) else (318,318) else if v < 707 then (66,640) else (316,316) else if v < 710 then if v < 709 then (1004,725) else (314,314) else if v < 711 then (2,708) else (312,312) else if v < 716 then if v < 714 then if v < 713 then (311,311) else (310,310) else if v < 715 then (309,309) else (308,308) else if v < 718 then if v < 717 then (1004,735) else (306,306) else if v < 719 then (2,716) else (304,304) else if v < 728 then if v < 724 then if v < 722 then if v < 721 then (303,303) else (302,302) else if v < 723 then (301,301) else (300,300) else if v < 726 then if v < 725 then (299,299) else (298,298) else if v < 727 then (297,297) else (296,296) else if v < 732 then if v < 730 then if v < 729 then (295,295) else (294,294) else if v < 731 then (293,293) else (292,292) else if v < 734 then if v < 733 then (291,291) else (290,290) else if v < 735 then (1022,735) else (288,288)

def recChunk23 (v : ℕ) : ℕ × ℕ := if v < 752 then if v < 744 then if v < 740 then if v < 738 then if v < 737 then (1004,752) else (286,286) else if v < 739 then (2,736) else (1007,755) else if v < 742 then if v < 741 then (1004,759) else (282,282) else if v < 743 then (2,740) else (1007,759) else if v < 748 then if v < 746 then if v < 745 then (1004,763) else (278,278) else if v < 747 then (2,744) else (1007,763) else if v < 750 then if v < 749 then (1004,767) else (274,274) else if v < 751 then (2,748) else (15,748) else if v < 760 then if v < 756 then if v < 754 then if v < 753 then (271,271) else (270,270) else if v < 755 then (114,752) else (268,268) else if v < 758 then if v < 757 then (267,267) else (266,266) else if v < 759 then (265,265) else (264,264) else if v < 764 then if v < 762 then if v < 761 then (263,263) else (262,262) else if v < 763 then (261,261) else (260,260) else if v < 766 then if v < 765 then (259,259) else (258,258) else if v < 767 then (114,748) else (256,256)

def recChunk24 (v : ℕ) : ℕ × ℕ := if v < 784 then if v < 776 then if v < 772 then if v < 770 then if v < 769 then (840,896) else (254,254) else if v < 771 then (2,768) else (847,915) else if v < 774 then if v < 773 then (4,768) else (847,901) else if v < 775 then (6,768) else (847,951) else if v < 780 then if v < 778 then if v < 777 then (840,909) else (246,246) else if v < 779 then (2,776) else (911,859) else if v < 782 then if v < 781 then (909,844) else (909,847) else if v < 783 then (6,776) else (15,776) else if v < 792 then if v < 788 then if v < 786 then if v < 785 then (239,239) else (238,238) else if v < 787 then (890,915) else (236,236) else if v < 790 then if v < 789 then (260,528) else (234,234) else if v < 791 then (4,786) else (232,232) else if v < 796 then if v < 794 then if v < 793 then (231,231) else (230,230) else if v < 795 then (890,927) else (228,228) else if v < 798 then if v < 797 then (227,227) else (226,226) else if v < 799 then (4,794) else (224,224)

def recChunk25 (v : ℕ) : ℕ × ℕ := if v < 816 then if v < 808 then if v < 804 then if v < 802 then if v < 801 then (32,768) else (288,513) else if v < 803 then (34,768) else (32,771) else if v < 806 then if v < 805 then (895,932) else (32,773) else if v < 807 then (2,804) else (32,775) else if v < 812 then if v < 810 then if v < 809 then (32,776) else (521,288) else if v < 811 then (890,943) else (521,298) else if v < 814 then if v < 813 then (36,776) else (32,781) else if v < 815 then (2,812) else (15,808) else if v < 824 then if v < 820 then if v < 818 then if v < 817 then (890,944) else (206,206) else if v < 819 then (890,951) else (204,204) else if v < 822 then if v < 821 then (4,816) else (895,949) else if v < 823 then (4,818) else (895,951) else if v < 828 then if v < 826 then if v < 825 then (890,957) else (198,198) else if v < 827 then (890,959) else (196,196) else if v < 830 then if v < 829 then (4,824) else (895,957) else if v < 831 then (4,826) else (15,826)

def recChunk26 (v : ℕ) : ℕ × ℕ := if v < 848 then if v < 840 then if v < 836 then if v < 834 then if v < 833 then (840,1008) else (190,190) else if v < 835 then (2,832) else (847,1011) else if v < 838 then if v < 837 then (4,832) else (847,1013) else if v < 839 then (847,1014) else (847,1015) else if v < 844 then if v < 842 then if v < 841 then (0,0) else (840,521) else if v < 843 then (840,2) else (840,11) else if v < 846 then if v < 845 then (840,4) else (840,13) else if v < 847 then (840,6) else (15,840) else if v < 856 then if v < 852 then if v < 850 then if v < 849 then (175,175) else (174,174) else if v < 851 then (1010,859) else (172,172) else if v < 854 then if v < 853 then (592,260) else (170,170) else if v < 855 then (592,326) else (168,168) else if v < 860 then if v < 858 then if v < 857 then (840,592) else (840,601) else if v < 859 then (840,82) else (840,603) else if v < 862 then if v < 861 then (840,596) else (162,162) else if v < 863 then (840,86) else (15,859)

def recChunk27 (v : ℕ) : ℕ × ℕ := if v < 880 then if v < 872 then if v < 868 then if v < 866 then if v < 865 then (1008,872) else (158,158) else if v < 867 then (34,832) else (32,835) else if v < 870 then if v < 869 then (36,832) else (32,837) else if v < 871 then (2,868) else (32,839) else if v < 876 then if v < 874 then if v < 873 then (840,32) else (840,553) else if v < 875 then (840,34) else (840,43) else if v < 878 then if v < 877 then (840,36) else (840,45) else if v < 879 then (840,38) else (15,872) else if v < 888 then if v < 884 then if v < 882 then if v < 881 then (1008,890) else (142,142) else if v < 883 then (114,832) else (140,140) else if v < 886 then if v < 885 then (4,880) else (895,1013) else if v < 887 then (114,836) else (114,839) else if v < 892 then if v < 890 then if v < 889 then (840,112) else (134,134) else if v < 891 then (114,840) else (114,859) else if v < 894 then if v < 893 then (840,116) else (840,125) else if v < 895 then (114,844) else (15,890)

def recChunk28 (v : ℕ) : ℕ × ℕ := if v < 912 then if v < 904 then if v < 900 then if v < 898 then if v < 897 then (127,127) else (126,126) else if v < 899 then (2,896) else (124,124) else if v < 902 then if v < 901 then (123,123) else (122,122) else if v < 903 then (896,6) else (120,120) else if v < 908 then if v < 906 then if v < 905 then (119,119) else (118,118) else if v < 907 then (896,10) else (116,116) else if v < 910 then if v < 909 then (909,1004) else (114,114) else if v < 911 then (2,908) else (15,909) else if v < 920 then if v < 916 then if v < 914 then if v < 913 then (111,111) else (110,110) else if v < 915 then (109,109) else (108,108) else if v < 918 then if v < 917 then (107,107) else (106,106) else if v < 919 then (105,105) else (104,104) else if v < 924 then if v < 922 then if v < 921 then (103,103) else (102,102) else if v < 923 then (101,101) else (100,100) else if v < 926 then if v < 925 then (99,99) else (98,98) else if v < 927 then (1022,927) else (96,96)

def recChunk29 (v : ℕ) : ℕ × ℕ := if v < 944 then if v < 936 then if v < 932 then if v < 930 then if v < 929 then (95,95) else (94,94) else if v < 931 then (896,34) else (92,92) else if v < 934 then if v < 933 then (420,896) else (420,901) else if v < 935 then (420,898) else (88,88) else if v < 940 then if v < 938 then if v < 937 then (416,776) else (86,86) else if v < 939 then (896,298) else (84,84) else if v < 942 then if v < 941 then (420,776) else (420,909) else if v < 943 then (420,778) else (15,941) else if v < 952 then if v < 948 then if v < 946 then if v < 945 then (79,79) else (78,78) else if v < 947 then (77,77) else (76,76) else if v < 950 then if v < 949 then (420,944) else (74,74) else if v < 951 then (73,73) else (72,72) else if v < 956 then if v < 954 then if v < 953 then (71,71) else (70,70) else if v < 955 then (69,69) else (68,68) else if v < 958 then if v < 957 then (67,67) else (66,66) else if v < 959 then (420,826) else (64,64)

def recChunk30 (v : ℕ) : ℕ × ℕ := if v < 976 then if v < 968 then if v < 964 then if v < 962 then if v < 961 then (63,63) else (62,62) else if v < 963 then (896,66) else (60,60) else if v < 966 then if v < 965 then (1012,973) else (58,58) else if v < 967 then (896,326) else (56,56) else if v < 972 then if v < 970 then if v < 969 then (840,896) else (840,905) else if v < 971 then (840,898) else (52,52) else if v < 974 then if v < 973 then (840,388) else (840,909) else if v < 975 then (840,390) else (15,973) else if v < 984 then if v < 980 then if v < 978 then if v < 977 then (47,47) else (46,46) else if v < 979 then (45,45) else (44,44) else if v < 982 then if v < 981 then (43,43) else (42,42) else if v < 983 then (41,41) else (40,40) else if v < 988 then if v < 986 then if v < 985 then (840,976) else (38,38) else if v < 987 then (37,37) else (36,36) else if v < 990 then if v < 989 then (35,35) else (34,34) else if v < 991 then (840,470) else (32,32)

def recChunk31 (v : ℕ) : ℕ × ℕ := if v < 1008 then if v < 1000 then if v < 996 then if v < 994 then if v < 993 then (1008,1004) else (30,30) else if v < 995 then (2,992) else (1007,1011) else if v < 998 then if v < 997 then (420,832) else (26,26) else if v < 999 then (420,834) else (420,839) else if v < 1004 then if v < 1002 then if v < 1001 then (840,416) else (22,22) else if v < 1003 then (840,418) else (840,427) else if v < 1006 then if v < 1005 then (420,840) else (420,973) else if v < 1007 then (420,842) else (15,1004) else if v < 1016 then if v < 1012 then if v < 1010 then if v < 1009 then (15,15) else (14,14) else if v < 1011 then (114,1008) else (12,12) else if v < 1014 then if v < 1013 then (420,1008) else (10,10) else if v < 1015 then (114,1012) else (8,8) else if v < 1020 then if v < 1018 then if v < 1017 then (840,1008) else (6,6) else if v < 1019 then (114,1016) else (4,4) else if v < 1022 then if v < 1021 then (420,1016) else (2,2) else if v < 1023 then (114,1004) else (0,0)

def recipeAt (v : ℕ) : ℕ × ℕ := if v < 512 then if v < 256 then if v < 128 then if v < 64 then if v < 32 then recChunk0 v else recChunk1 v else if v < 96 then recChunk2 v else recChunk3 v else if v < 192 then if v < 160 then recChunk4 v else recChunk5 v else if v < 224 then recChunk6 v else recChunk7 v else if v < 384 then if v < 320 then if v < 288 then recChunk8 v else recChunk9 v else if v < 352 then recChunk10 v else recChunk11 v else if v < 448 then if v < 416 then recChunk12 v else recChunk13 v else if v < 480 then recChunk14 v else recChunk15 v else if v < 768 then if v < 640 then if v < 576 then if v < 544 then recChunk16 v else recChunk17 v else if v < 608 then recChunk18 v else recChunk19 v else if v < 704 then if v < 672 then recChunk20 v else recChunk21 v else if v < 736 then recChunk22 v else recChunk23 v else if v < 896 then if v < 832 then if v < 800 then recChunk24 v else recChunk25 v else if v < 864 then recChunk26 v else recChunk27 v else if v < 960 then if v < 928 then recChunk28 v else recChunk29 v else if v < 992 then recChunk30 v else recChunk31 v

def raw4 : Finset ℕ := {0, 1023, 15, 114, 420, 840}

def stepReady (av : Finset ℕ) (x : ℕ) : Bool :=
  let r := recipeAt x
  decide (x ∈ av ∨ (r.1 ∈ av ∧ x = 1023 ^^^ r.1) ∨
    (r.1 ∈ av ∧ r.2 ∈ av ∧ r.1 ≠ r.2 ∧ (x = r.1 &&& r.2 ∨ x = r.1 ||| r.2)))

def seqReady (av : Finset ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => stepReady av x && seqReady (insert x av) xs

def checkCone (i : ℕ) : Bool :=
  seqReady raw4 (coneAt i) && decide (i ∈ raw4 ∪ (coneAt i).toFinset)

def checkConeBlock (n : ℕ) : Bool :=
  (List.range 32).all (fun i => checkCone (32*n+i))

theorem checkedBlock0 : checkConeBlock 0 = true := by decide +kernel
theorem checkedBlock1 : checkConeBlock 1 = true := by decide +kernel
theorem checkedBlock2 : checkConeBlock 2 = true := by decide +kernel
theorem checkedBlock3 : checkConeBlock 3 = true := by decide +kernel
theorem checkedBlock4 : checkConeBlock 4 = true := by decide +kernel
theorem checkedBlock5 : checkConeBlock 5 = true := by decide +kernel
theorem checkedBlock6 : checkConeBlock 6 = true := by decide +kernel
theorem checkedBlock7 : checkConeBlock 7 = true := by decide +kernel
theorem checkedBlock8 : checkConeBlock 8 = true := by decide +kernel
theorem checkedBlock9 : checkConeBlock 9 = true := by decide +kernel
theorem checkedBlock10 : checkConeBlock 10 = true := by decide +kernel
theorem checkedBlock11 : checkConeBlock 11 = true := by decide +kernel
theorem checkedBlock12 : checkConeBlock 12 = true := by decide +kernel
theorem checkedBlock13 : checkConeBlock 13 = true := by decide +kernel
theorem checkedBlock14 : checkConeBlock 14 = true := by decide +kernel
theorem checkedBlock15 : checkConeBlock 15 = true := by decide +kernel
theorem checkedBlock16 : checkConeBlock 16 = true := by decide +kernel
theorem checkedBlock17 : checkConeBlock 17 = true := by decide +kernel
theorem checkedBlock18 : checkConeBlock 18 = true := by decide +kernel
theorem checkedBlock19 : checkConeBlock 19 = true := by decide +kernel
theorem checkedBlock20 : checkConeBlock 20 = true := by decide +kernel
theorem checkedBlock21 : checkConeBlock 21 = true := by decide +kernel
theorem checkedBlock22 : checkConeBlock 22 = true := by decide +kernel
theorem checkedBlock23 : checkConeBlock 23 = true := by decide +kernel
theorem checkedBlock24 : checkConeBlock 24 = true := by decide +kernel
theorem checkedBlock25 : checkConeBlock 25 = true := by decide +kernel
theorem checkedBlock26 : checkConeBlock 26 = true := by decide +kernel
theorem checkedBlock27 : checkConeBlock 27 = true := by decide +kernel
theorem checkedBlock28 : checkConeBlock 28 = true := by decide +kernel
theorem checkedBlock29 : checkConeBlock 29 = true := by decide +kernel
theorem checkedBlock30 : checkConeBlock 30 = true := by decide +kernel
theorem checkedBlock31 : checkConeBlock 31 = true := by decide +kernel

theorem allConeBlocks : ∀ n : ℕ, n < 32 → checkConeBlock n = true
  | 0, _ => checkedBlock0
  | 1, _ => checkedBlock1
  | 2, _ => checkedBlock2
  | 3, _ => checkedBlock3
  | 4, _ => checkedBlock4
  | 5, _ => checkedBlock5
  | 6, _ => checkedBlock6
  | 7, _ => checkedBlock7
  | 8, _ => checkedBlock8
  | 9, _ => checkedBlock9
  | 10, _ => checkedBlock10
  | 11, _ => checkedBlock11
  | 12, _ => checkedBlock12
  | 13, _ => checkedBlock13
  | 14, _ => checkedBlock14
  | 15, _ => checkedBlock15
  | 16, _ => checkedBlock16
  | 17, _ => checkedBlock17
  | 18, _ => checkedBlock18
  | 19, _ => checkedBlock19
  | 20, _ => checkedBlock20
  | 21, _ => checkedBlock21
  | 22, _ => checkedBlock22
  | 23, _ => checkedBlock23
  | 24, _ => checkedBlock24
  | 25, _ => checkedBlock25
  | 26, _ => checkedBlock26
  | 27, _ => checkedBlock27
  | 28, _ => checkedBlock28
  | 29, _ => checkedBlock29
  | 30, _ => checkedBlock30
  | 31, _ => checkedBlock31
  | n + 32, h => by omega

theorem okConeTable : ∀ i : Fin 1024,
    seqReady raw4 (coneAt i.val) = true ∧ i.val ∈ raw4 ∪ (coneAt i.val).toFinset := by
  intro i
  have hi := i.isLt
  have hc : (List.range 32).all (fun j => checkCone (32*(i.val/32)+j)) = true :=
    allConeBlocks (i.val/32) (by omega)
  have h := List.all_eq_true.mp hc (i.val % 32) (List.mem_range.mpr (by omega))
  rw [show 32 * (i.val / 32) + i.val % 32 = i.val by omega] at h
  simpa only [checkCone, Bool.and_eq_true, decide_eq_true_eq] using h

theorem stepReadyMono {av av' : Finset ℕ} {x : ℕ} (h : av ⊆ av') (hx : stepReady av x = true) :
    stepReady av' x = true := by
  unfold stepReady at *
  simp only [decide_eq_true_eq] at *
  rcases hx with h0 | ⟨h1, he⟩ | ⟨h1, h2, hn, he⟩
  · exact Or.inl (h h0)
  · exact Or.inr (Or.inl ⟨h h1, he⟩)
  · exact Or.inr (Or.inr ⟨h h1, h h2, hn, he⟩)

theorem seqReadyMono {xs : List ℕ} {av av' : Finset ℕ} (h : av ⊆ av') (hh : seqReady av xs = true) :
    seqReady av' xs = true := by
  induction xs generalizing av av' with
  | nil => rfl
  | cons x xs ih =>
    simp only [seqReady, Bool.and_eq_true] at *
    exact ⟨stepReadyMono h hh.1, ih (Finset.insert_subset_insert _ h) hh.2⟩

theorem pool_cons (av : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    av ∪ (x :: xs).toFinset = insert x av ∪ xs.toFinset := by
  ext t
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
  tauto

theorem seqReadyAppend {av : Finset ℕ} {xs ys : List ℕ}
    (hx : seqReady av xs = true) (hy : seqReady (av ∪ xs.toFinset) ys = true) :
    seqReady av (xs ++ ys) = true := by
  induction xs generalizing av with
  | nil => simpa using hy
  | cons x xs ih =>
    simp only [seqReady, Bool.and_eq_true, List.cons_append] at hx ⊢
    exact ⟨hx.1, ih hx.2 (pool_cons av x xs ▸ hy)⟩

theorem coneReady {vs : List ℕ} (hvs : ∀ v ∈ vs, v < 1024) :
    seqReady raw4 (vs.flatMap coneAt) = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    apply seqReadyAppend
    · exact (okConeTable ⟨v,hvs v (by simp)⟩).1
    · exact seqReadyMono Finset.subset_union_left (ih fun x hx => hvs x (by simp [hx]))

theorem buildAvMono {av av' : Finset ℕ} {g k : ℕ}
    (h : build bop (uop 1023) g k av) (hs : av ⊆ av') :
    build bop (uop 1023) g k av' := by
  induction k generalizing av av' with
  | zero => exact hs h
  | succ k ih =>
    rcases h with h | ⟨a,ha,b,hb,hn,z,hz,hr⟩ | ⟨a,ha,z,hz,hr⟩
    · exact Or.inl (ih h hs)
    · exact Or.inr (Or.inl ⟨a,hs ha,b,hs hb,hn,z,hz,ih hr (Finset.insert_subset_insert _ hs)⟩)
    · exact Or.inr (Or.inr ⟨a,hs ha,z,hz,ih hr (Finset.insert_subset_insert _ hs)⟩)

theorem appendRecipe {av : Finset ℕ} {xs : List ℕ} {g d : ℕ}
    (ok : seqReady av xs = true) (hb : build bop (uop 1023) g d (av ∪ xs.toFinset)) :
    build bop (uop 1023) g (d + ((av ∪ xs.toFinset).card - av.card)) av := by
  induction xs generalizing av with
  | nil => simpa using hb
  | cons x xs ih =>
    simp only [seqReady, Bool.and_eq_true] at ok
    rw [pool_cons] at hb ⊢
    have tail := ih ok.2 hb
    by_cases hm : x ∈ av
    · simpa only [Finset.insert_eq_of_mem hm] using tail
    · have c := Finset.card_insert_of_notMem hm
      have l : (insert x av).card ≤ (insert x av ∪ xs.toFinset).card :=
        Finset.card_le_card Finset.subset_union_left
      rw [show d + ((insert x av ∪ xs.toFinset).card - av.card) =
        (d + ((insert x av ∪ xs.toFinset).card - (insert x av).card)) + 1 by omega]
      have hr := ok.1
      unfold stepReady at hr
      simp only [decide_eq_true_eq] at hr
      rcases hr with hh | ⟨ha,he⟩ | ⟨ha,hb',hne,he⟩
      · exact False.elim (hm hh)
      · exact Or.inr (Or.inr ⟨_, ha, x, by simpa [uop] using he, tail⟩)
      · exact Or.inr (Or.inl ⟨_,ha,_,hb',hne,x,by simpa [bop] using he,tail⟩)

theorem fourReplay {vs : List ℕ} (hvs : ∀ v ∈ vs, v < 1024) {g d : ℕ}
    (hb : build bop (uop 1023) g d (raw4 ∪ vs.toFinset)) :
    build bop (uop 1023) g (d + (vs.flatMap coneAt).eraseDups.length) raw4 := by
  let xs := vs.flatMap coneAt
  have incl : raw4 ∪ vs.toFinset ⊆ raw4 ∪ xs.toFinset := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ h
    · have hv := List.mem_toFinset.mp h
      rcases Finset.mem_union.mp (okConeTable ⟨x,hvs x hv⟩).2 with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
          ⟨x,hv,List.mem_toFinset.mp h⟩))
  have hmain := appendRecipe (coneReady hvs) (buildAvMono hb incl)
  have heq : xs.eraseDups.toFinset = xs.toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_eraseDups]
  have hlen := List.toFinset_card_le (l := xs.eraseDups)
  rw [heq] at hlen
  have hsum := Finset.card_union_le raw4 xs.toFinset
  apply build_mono hmain
  change d + ((raw4 ∪ xs.toFinset).card - raw4.card) ≤ d + xs.eraseDups.length
  omega

theorem priceCount {α : Type} [DecidableEq α] (c : α → Bool) (ws : List α) (hw : ws.Nodup) :
    price c ws.toFinset = ws.countP c := by
  induction ws with
  | nil => simp [price]
  | cons a ws ih =>
    have ha := List.nodup_cons.mp hw
    rw [List.toFinset_cons, priceFresh c (by simpa using ha.1), ih ha.2]
    cases hh : c a <;> simp [hh]
end PEqualNP.Outside.L_meta_55999_not_aux

namespace PEqualNP.Outside.L_meta_55999_not_aux.Three

open PEqualNP.Outside.L_meta_55999_not_aux.Search PEqualNP.Outside.L_meta_55999_not_aux.Four

def ix9 : List Nat := [0, 0, 0, 0, 3, 3, 3, 3, 1, 2, 4, 5, 1, 2, 4, 5]
def inputs9 : List Nat := [0, 65535, 13071, 22000, 60928]
set_option maxRecDepth 100000 in
theorem run9 : inputs9.sublists.all (fun ws => !LS 255 65535 0 8 true 2 ws) = true := by
  decide +kernel

def ix13 : List Nat := [0, 0, 0, 2, 2, 2, 3, 3, 3, 1, 4, 5, 1, 4, 5, 1, 4, 5]
def inputs13 : List Nat := [0, 262143, 37439, 112576, 224312]
set_option maxRecDepth 100000 in
theorem run13 : inputs13.sublists.all (fun ws => !LS 511 262143 0 9 true 4 ws) = true := by
  decide +kernel

def ix29 : List Nat := [0, 0, 2, 2, 3, 3, 4, 4, 1, 5, 1, 5, 1, 5, 1, 5]
def inputs29 : List Nat := [0, 65535, 21775, 22000, 43724]
set_option maxRecDepth 100000 in
theorem run29 : inputs29.sublists.all (fun ws => !LS 255 65535 0 8 true 3 ws) = true := by
  decide +kernel

def ix41 : List Nat := [0, 0, 0, 3, 3, 3, 5, 5, 5, 1, 2, 4, 1, 2, 4, 1, 2, 4]
def inputs41 : List Nat := [0, 262143, 112135, 186936, 224704]
set_option maxRecDepth 100000 in
theorem run41 : inputs41.sublists.all (fun ws => !LS 511 262143 0 9 true 4 ws) = true := by
  decide +kernel

theorem threeNo9 : ¬ build bop (uop 63) 9 2 ({0,63,7,26,52} : Finset ℕ) := by
  intro h
  have hm := liftBuild (fun x => pack ix9 x) (pack_and ix9) (pack_or ix9) (pack_xor ix9) h
  have im : Finset.image (pack ix9) ({0,63,7,26,52} : Finset ℕ) = inputs9.toFinset := by decide +kernel
  rw [im] at hm
  exact rejectPacked 2 0 8 255 65535 inputs9 (by decide +kernel) (by decide +kernel) run9 hm

theorem threeNo13 : ¬ build bop (uop 63) 13 4 ({0,63,7,26,52} : Finset ℕ) := by
  intro h
  have hm := liftBuild (fun x => pack ix13 x) (pack_and ix13) (pack_or ix13) (pack_xor ix13) h
  have im : Finset.image (pack ix13) ({0,63,7,26,52} : Finset ℕ) = inputs13.toFinset := by decide +kernel
  rw [im] at hm
  exact rejectPacked 4 0 9 511 262143 inputs13 (by decide +kernel) (by decide +kernel) run13 hm

theorem threeNo29 : ¬ build bop (uop 63) 29 3 ({0,63,7,26,52} : Finset ℕ) := by
  intro h
  have hm := liftBuild (fun x => pack ix29 x) (pack_and ix29) (pack_or ix29) (pack_xor ix29) h
  have im : Finset.image (pack ix29) ({0,63,7,26,52} : Finset ℕ) = inputs29.toFinset := by decide +kernel
  rw [im] at hm
  exact rejectPacked 3 0 8 255 65535 inputs29 (by decide +kernel) (by decide +kernel) run29 hm

theorem threeNo41 : ¬ build bop (uop 63) 41 4 ({0,63,7,26,52} : Finset ℕ) := by
  intro h
  have hm := liftBuild (fun x => pack ix41 x) (pack_and ix41) (pack_or ix41) (pack_xor ix41) h
  have im : Finset.image (pack ix41) ({0,63,7,26,52} : Finset ℕ) = inputs41.toFinset := by decide +kernel
  rw [im] at hm
  exact rejectPacked 4 0 9 511 262143 inputs41 (by decide +kernel) (by decide +kernel) run41 hm

def cuts4 : List (List ℕ) := [[4, 5, 6, 7, 8, 9], [0, 2, 3, 7, 8, 9], [0, 1, 3, 4, 6, 9], [0, 1, 2, 4, 5, 7]]
def src3 (w : ℕ) : Bool := w == 0 || w == 63 || w == 7 || w == 26 || w == 52
def easy3 (w : ℕ) : Bool := src3 w || [2,4,11,16,31,37,55,56,62].contains w
def bound3 (g : ℕ) : ℕ := if g = 9 then 2 else if g = 29 then 3 else 4
def burn3 (w : ℕ) : Bool := w == 0 || w == 63
def p3check (g k : ℕ) (ws : List ℕ) (r : List ℕ) : Bool :=
  let vs := ws.map (bitProject r)
  vs.all easy3 && vs.countP (fun a => !src3 a) + k ≤ bound3 (bitProject r g) + vs.countP burn3
def extra4 (g k : ℕ) (ws : List ℕ) : Bool := !(cuts4.any (p3check g k ws))

def tab153k2 (i : ℕ) : List (List ℕ) := (if i < 217 then (if i < 183 then (if i = 53 then [[47,182]] else []) else (if i = 183 then [[367,502]] else [])) else (if i < 251 then (if i = 217 then [[46,840],[10,876],[12,874],[14,872]] else []) else (if i = 251 then [[47,841],[15,873]] else [])))

def tab153k3 (i : ℕ) : List (List ℕ) := (if i < 183 then (if i < 53 then (if i < 25 then (if i = 23 then [[15,19,133]] else []) else (if i < 28 then (if i = 25 then [[12,98,840],[14,96,840]] else []) else (if i = 28 then [[15,176,603,909]] else []))) else (if i < 83 then (if i = 53 then [[15,32,182]] else []) else (if i < 119 then (if i = 83 then [[19,890,1008]] else []) else (if i = 119 then [[133,1004,1008]] else [])))) else (if i < 203 then (if i < 186 then (if i = 183 then [[32,335,502]] else []) else (if i < 201 then (if i = 186 then [[14,890,1004]] else []) else (if i = 201 then [[127,430,840],[126,431,840]] else []))) else (if i < 218 then (if i < 217 then (if i = 203 then [[10,895,1004],[12,890,1007]] else []) else (if i = 217 then [[10,36,840],[114,326,431],[12,34,840],[14,32,840]] else [])) else (if i < 251 then (if i = 218 then [[10,292,840],[14,288,840]] else []) else (if i = 251 then [[127,326,420],[15,32,841]] else [])))))

def tab153k4 (i : ℕ) : List (List ℕ) := (if i < 136 then (if i < 68 then (if i < 34 then (if i < 14 then (if i < 11 then (if i = 9 then [[34,420,431,847]] else []) else (if i < 13 then (if i = 11 then [[114,420,592,847],[12,114,840,1007]] else []) else (if i = 13 then [[15,126,420,840]] else []))) else (if i < 26 then (if i < 21 then (if i = 14 then [[114,335,420,502],[15,19,890,1004]] else []) else (if i = 21 then [[15,114,133,1004]] else [])) else (if i < 29 then (if i = 26 then [[114,176,420,1008]] else []) else (if i = 29 then [[15,114,326,420]] else [])))) else (if i < 48 then (if i < 39 then (if i < 38 then (if i = 34 then [[15,502,890,1004]] else []) else (if i = 38 then [[15,114,176,420]] else [])) else (if i < 43 then (if i = 39 then [[420,431,847,909]] else []) else (if i = 43 then [[603,840,909,1008]] else []))) else (if i < 58 then (if i < 49 then (if i = 48 then [[14,114,420,840]] else []) else (if i = 49 then [[127,431,502,840]] else [])) else (if i < 60 then (if i = 58 then [[15,127,890,1004]] else []) else (if i = 60 then [[114,420,847,896]] else []))))) else (if i < 107 then (if i < 81 then (if i < 78 then (if i = 68 then [[15,19,420,890]] else []) else (if i < 80 then (if i = 78 then [[15,114,176,603]] else []) else (if i = 80 then [[114,127,603,847]] else []))) else (if i < 95 then (if i < 82 then (if i = 81 then [[114,890,1004,1008]] else []) else (if i = 82 then [[15,114,420,841]] else [])) else (if i < 104 then (if i = 95 then [[183,420,909,1008],[15,19,890]] else []) else (if i = 104 then [[15,133,420,1004]] else [])))) else (if i < 120 then (if i < 117 then (if i < 109 then (if i = 107 then [[15,431,890,1004]] else []) else (if i = 109 then [[15,19,840,909]] else [])) else (if i < 118 then (if i = 117 then [[10,15,890,1004]] else []) else (if i = 118 then [[15,430,840,890]] else []))) else (if i < 123 then (if i < 122 then (if i = 120 then [[133,420,840,1008]] else []) else (if i = 122 then [[420,847,909,1008],[15,298,420,840]] else [])) else (if i < 131 then (if i = 123 then [[420,832,909,1008]] else []) else (if i = 131 then [[15,133,1004]] else [])))))) else (if i < 199 then (if i < 167 then (if i < 150 then (if i < 140 then (if i = 136 then [[15,108,114,840]] else []) else (if i < 147 then (if i = 140 then [[15,114,182,420]] else []) else (if i = 147 then [[19,114,840,1008],[15,183,603,909]] else []))) else (if i < 160 then (if i < 151 then (if i = 150 then [[114,127,176,420]] else []) else (if i = 151 then [[12,15,890,1004]] else [])) else (if i < 164 then (if i = 160 then [[15,133,890,1004]] else []) else (if i = 164 then [[420,890,1004,1008]] else [])))) else (if i < 185 then (if i < 174 then (if i < 172 then (if i = 167 then [[36,114,127,847],[15,114,420,846]] else []) else (if i = 172 then [[114,420,847,1008],[15,133,603,840],[15,890,1004,1022]] else [])) else (if i < 182 then (if i = 174 then [[15,603,847,909]] else []) else (if i = 182 then [[15,872,890,1004]] else []))) else (if i < 190 then (if i < 187 then (if i = 185 then [[114,183,603,1008]] else []) else (if i = 187 then [[14,420,840,890]] else [])) else (if i < 191 then (if i = 190 then [[15,890,1004,1008]] else []) else (if i = 191 then [[890,1004,1008]] else []))))) else (if i < 215 then (if i < 205 then (if i < 203 then (if i < 201 then (if i = 199 then [[114,176,420,431]] else []) else (if i = 201 then [[10,127,420,840],[12,114,431,840]] else [])) else (if i < 204 then (if i = 203 then [[114,431,502,847]] else []) else (if i = 204 then [[10,420,840,895]] else []))) else (if i < 212 then (if i < 206 then (if i = 205 then [[840,909,1004,1008]] else []) else (if i = 206 then [[114,420,847,1010]] else [])) else (if i < 213 then (if i = 212 then [[114,603,847,1008]] else []) else (if i = 213 then [[114,603,832,1008]] else [])))) else (if i < 240 then (if i < 235 then (if i < 232 then (if i = 215 then [[15,126,840,1004]] else []) else (if i = 232 then [[603,840,890,1008]] else [])) else (if i < 237 then (if i = 235 then [[15,114,430,840]] else []) else (if i = 237 then [[127,420,502,847]] else []))) else (if i < 244 then (if i < 241 then (if i = 240 then [[114,420,847,1012]] else []) else (if i = 241 then [[15,19,114,890]] else [])) else (if i < 250 then (if i = 244 then [[15,176,420,909]] else []) else (if i = 250 then [[14,114,840,1004]] else [])))))))

def tab153k5 (i : ℕ) : List (List ℕ) := (if i < 120 then (if i < 66 then (if i < 35 then (if i < 14 then (if i < 12 then (if i < 3 then (if i = 2 then [[15,420,840,909,1008]] else []) else (if i = 3 then [[420,840,909,1008]] else [])) else (if i < 13 then (if i = 12 then [[15,114,127,183,420]] else []) else (if i = 13 then [[12,15,114,420,840]] else []))) else (if i < 22 then (if i < 15 then (if i = 14 then [[15,114,320,420,502]] else []) else (if i = 15 then [[15,114,420,502,847]] else [])) else (if i < 24 then (if i = 22 then [[15,114,133,420,840]] else []) else (if i < 34 then (if i = 24 then [[15,114,176,420,1023]] else []) else (if i = 34 then [[15,114,420,840,1022]] else []))))) else (if i < 47 then (if i < 38 then (if i < 36 then (if i = 35 then [[15,420,502,840,890]] else []) else (if i = 36 then [[114,420,431,840,847]] else [])) else (if i < 39 then (if i = 38 then [[15,114,176,420],[0,15,114,176,420]] else []) else (if i < 40 then (if i = 39 then [[15,114,127,420,847]] else []) else (if i = 40 then [[114,127,420,847]] else [])))) else (if i < 55 then (if i < 52 then (if i = 47 then [[15,36,114,127,840]] else []) else (if i = 52 then [[15,114,420,840,1008]] else [])) else (if i < 59 then (if i = 55 then [[15,603,840,909]] else []) else (if i < 61 then (if i = 59 then [[15,127,420,840,890]] else []) else (if i = 61 then [[15,114,183,420,431]] else [])))))) else (if i < 92 then (if i < 82 then (if i < 78 then (if i < 74 then (if i = 66 then [[15,114,420,890,1004]] else []) else (if i = 74 then [[114,420,840,1008,1010]] else [])) else (if i < 81 then (if i = 78 then [[15,19,114,840,1004]] else []) else (if i = 81 then [[114,127,420,431,840],[15,420,840,847,909]] else []))) else (if i < 86 then (if i < 83 then (if i = 82 then [[114,420,840,890,1008]] else []) else (if i = 83 then [[15,114,431,502,840]] else [])) else (if i < 88 then (if i = 86 then [[15,114,420,840,1010]] else []) else (if i < 89 then (if i = 88 then [[15,114,420,431,847]] else []) else (if i = 89 then [[114,420,431,847]] else []))))) else (if i < 107 then (if i < 98 then (if i < 93 then (if i = 92 then [[15,114,603,840,1008]] else []) else (if i = 93 then [[114,603,840,1008],[15,114,890,1004]] else [])) else (if i < 103 then (if i = 98 then [[15,114,502,840,1004]] else []) else (if i < 104 then (if i = 103 then [[15,114,420,847,1004]] else []) else (if i = 104 then [[15,114,176,420,847]] else [])))) else (if i < 117 then (if i < 108 then (if i = 107 then [[15,183,420,909]] else []) else (if i = 108 then [[114,420,840,1008,1012],[15,420,431,840,890]] else [])) else (if i < 118 then (if i = 117 then [[15,127,420,502,840]] else []) else (if i < 119 then (if i = 118 then [[10,15,420,840,890]] else []) else (if i = 119 then [[114,420,840,847,1008]] else []))))))) else (if i < 190 then (if i < 159 then (if i < 140 then (if i < 132 then (if i < 122 then (if i = 120 then [[15,114,420,840,1012]] else []) else (if i = 122 then [[15,114,127,840,1004]] else [])) else (if i < 134 then (if i = 132 then [[15,133,420,840],[15,19,114,420,840]] else []) else (if i = 134 then [[15,420,847,909],[15,114,603,840,890]] else []))) else (if i < 145 then (if i < 144 then (if i = 140 then [[114,420,502,840,1008]] else []) else (if i = 144 then [[15,114,183,420,1008]] else [])) else (if i < 147 then (if i = 145 then [[114,183,420,1008],[15,34,420,431,840]] else []) else (if i < 158 then (if i = 147 then [[15,114,420,592,840]] else []) else (if i = 158 then [[114,420,847,1008,1023]] else []))))) else (if i < 172 then (if i < 164 then (if i < 161 then (if i = 159 then [[15,19,114,840]] else []) else (if i = 161 then [[15,133,420,840,890]] else [])) else (if i < 167 then (if i = 164 then [[114,127,420,840,1008]] else []) else (if i < 171 then (if i = 167 then [[6,15,114,420,840]] else []) else (if i = 171 then [[15,114,420,847,1008],[15,114,431,840,1004],[15,114,603,840,847]] else [])))) else (if i < 175 then (if i < 173 then (if i = 172 then [[114,420,847,1008],[15,114,420,832,1008],[0,114,420,847,1008]] else []) else (if i = 173 then [[114,420,832,1008],[15,420,840,890,1022]] else [])) else (if i < 176 then (if i = 175 then [[15,420,431,840,909]] else []) else (if i < 188 then (if i = 176 then [[114,420,840,1008,1016],[15,420,890,1004]] else []) else (if i = 188 then [[15,114,420,840,1016]] else [])))))) else (if i < 220 then (if i < 203 then (if i < 192 then (if i < 191 then (if i = 190 then [[15,420,840,909,1004]] else []) else (if i = 191 then [[15,420,840,890,1008]] else [])) else (if i < 196 then (if i = 192 then [[420,840,890,1008]] else []) else (if i < 197 then (if i = 196 then [[15,114,420,840,896]] else []) else (if i = 197 then [[15,114,183,603]] else [])))) else (if i < 215 then (if i < 213 then (if i = 203 then [[15,890,1004]] else []) else (if i = 213 then [[114,420,431,840,1008],[15,114,420,847,890]] else [])) else (if i < 216 then (if i = 215 then [[12,15,114,840,1004]] else []) else (if i < 217 then (if i = 216 then [[15,114,127,603,840]] else []) else (if i = 217 then [[15,840,909,1004]] else []))))) else (if i < 241 then (if i < 228 then (if i < 224 then (if i = 220 then [[15,114,420,521,840]] else []) else (if i = 224 then [[15,114,603,847]] else [])) else (if i < 235 then (if i = 228 then [[114,420,840,1004,1008]] else []) else (if i < 236 then (if i = 235 then [[10,15,114,420,840]] else []) else (if i = 236 then [[15,114,840,1004,1022]] else [])))) else (if i < 244 then (if i < 243 then (if i = 241 then [[15,114,176,420,840]] else []) else (if i = 243 then [[114,127,420,840,847]] else [])) else (if i < 254 then (if i = 244 then [[15,114,183,420,502],[15,603,840,890]] else []) else (if i < 255 then (if i = 254 then [[15,114,840,1004,1008]] else []) else (if i = 255 then [[114,840,1004,1008]] else []))))))))

def tab153k6 (i : ℕ) : List (List ℕ) := (if i < 131 then (if i < 52 then (if i < 38 then (if i < 15 then (if i = 11 then [[15,114,840,1004]] else []) else (if i = 15 then [[15,420,840,909]] else [])) else (if i < 39 then (if i = 38 then [[15,114,420,840,1008,1023]] else []) else (if i = 39 then [[114,420,840,1008,1023]] else []))) else (if i < 94 then (if i < 53 then (if i = 52 then [[15,114,420,840,1008],[0,15,114,420,840,1008]] else []) else (if i = 53 then [[114,420,840,1008],[0,114,420,840,1008]] else [])) else (if i < 105 then (if i = 94 then [[15,114,420,840,890]] else []) else (if i = 105 then [[15,114,603,840]] else [])))) else (if i < 176 then (if i < 157 then (if i < 152 then (if i = 131 then [[15,114,420,840,847]] else []) else (if i = 152 then [[15,114,420,502,840]] else [])) else (if i < 170 then (if i = 157 then [[15,114,183,420]] else []) else (if i = 170 then [[15,114,420,847,1023]] else []))) else (if i < 204 then (if i < 184 then (if i = 176 then [[15,114,127,420,840]] else []) else (if i = 184 then [[15,114,420,847],[0,15,114,420,847]] else [])) else (if i < 225 then (if i = 204 then [[15,420,840,890]] else []) else (if i < 240 then (if i = 225 then [[15,114,420,431,840]] else []) else (if i = 240 then [[15,114,420,840,1004]] else []))))))

def tab153k7 (i : ℕ) : List (List ℕ) := (if i < 65 then (if i = 51 then [[15,114,420,840,1023]] else []) else (if i = 65 then [[15,114,420,840],[0,15,114,420,840]] else []))

def tab153 (k : ℕ) (i : Fin 256) : List (List ℕ) :=
  match k with
  | 2 => tab153k2 i.val
  | 3 => tab153k3 i.val
  | 4 => tab153k4 i.val
  | 5 => tab153k5 i.val
  | 6 => tab153k6 i.val
  | 7 => tab153k7 i.val
  | _ => []

def pairs153 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 5), (0, 6), (0, 8), (0, 9), (3, 1), (3, 2), (3, 5), (3, 6), (3, 8), (3, 9), (4, 1), (4, 2), (4, 5), (4, 6), (4, 8), (4, 9), (7, 1), (7, 2), (7, 5), (7, 6), (7, 8), (7, 9)]

def tab217k2 (i : ℕ) : List (List ℕ) := (if i < 117 then (if i = 25 then [[110,840],[108,842]] else []) else (if i < 119 then (if i = 117 then [[127,166]] else []) else (if i = 119 then [[383,422]] else [])))

def tab217k3 (i : ℕ) : List (List ℕ) := (if i < 119 then (if i < 55 then (if i < 33 then (if i = 25 then [[2,108,840]] else []) else (if i = 33 then [[15,298,502]] else [])) else (if i < 97 then (if i = 55 then [[164,909,1008],[420,653,1008],[420,752,909]] else []) else (if i < 117 then (if i = 97 then [[859,909,1008]] else []) else (if i = 117 then [[2,127,164]] else [])))) else (if i < 159 then (if i < 148 then (if i = 119 then [[2,383,420]] else []) else (if i < 151 then (if i = 148 then [[303,502,890]] else []) else (if i = 151 then [[15,114,166]] else []))) else (if i < 185 then (if i = 159 then [[2,127,859]] else []) else (if i < 217 then (if i = 185 then [[374,431,847]] else []) else (if i = 217 then [[114,326,431]] else [])))))

def tab217k4 (i : ℕ) : List (List ℕ) := (if i < 129 then (if i < 67 then (if i < 39 then (if i < 19 then (if i < 14 then (if i = 11 then [[114,420,592,847]] else []) else (if i < 16 then (if i = 14 then [[15,114,127,859]] else []) else (if i = 16 then [[15,133,420,502]] else []))) else (if i < 28 then (if i = 19 then [[15,431,502,890],[15,114,292,890]] else []) else (if i < 29 then (if i = 28 then [[15,36,114,183]] else []) else (if i = 29 then [[15,114,326,420]] else [])))) else (if i < 56 then (if i < 43 then (if i = 39 then [[420,431,847,909]] else []) else (if i < 49 then (if i = 43 then [[603,840,909,1008]] else []) else (if i = 49 then [[127,431,502,840]] else []))) else (if i < 63 then (if i < 57 then (if i = 56 then [[15,114,292,847],[15,840,859,909]] else []) else (if i = 57 then [[256,420,909,1008]] else [])) else (if i < 65 then (if i = 63 then [[114,133,420,1008]] else []) else (if i = 65 then [[15,114,298,420]] else []))))) else (if i < 104 then (if i < 76 then (if i < 68 then (if i = 67 then [[15,164,909],[15,420,653]] else []) else (if i < 69 then (if i = 68 then [[15,271,420,909]] else []) else (if i = 69 then [[271,420,909]] else []))) else (if i < 94 then (if i < 78 then (if i = 76 then [[420,502,890,1008]] else []) else (if i = 78 then [[15,114,176,603]] else [])) else (if i < 95 then (if i = 94 then [[114,840,859,1008]] else []) else (if i = 95 then [[183,420,909,1008]] else [])))) else (if i < 107 then (if i < 105 then (if i = 104 then [[15,114,420,752],[15,114,164,1008]] else []) else (if i < 106 then (if i = 105 then [[114,164,1008],[114,420,752],[114,271,420,752]] else []) else (if i = 106 then [[15,370,420,1008]] else []))) else (if i < 115 then (if i < 109 then (if i = 107 then [[370,420,1008]] else []) else (if i = 109 then [[15,859,909],[15,19,840,909]] else [])) else (if i < 128 then (if i = 115 then [[15,114,133,603]] else []) else (if i = 128 then [[15,502,603,890]] else [])))))) else (if i < 199 then (if i < 156 then (if i < 146 then (if i < 136 then (if i = 129 then [[114,431,603,847]] else []) else (if i < 139 then (if i = 136 then [[15,108,114,840]] else []) else (if i = 139 then [[15,114,840,876]] else []))) else (if i < 148 then (if i < 147 then (if i = 146 then [[15,114,859,1008]] else []) else (if i = 147 then [[114,859,1008],[19,114,840,1008],[15,183,603,909]] else [])) else (if i < 151 then (if i = 148 then [[15,288,502,890]] else []) else (if i = 151 then [[2,15,114,164]] else [])))) else (if i < 180 then (if i < 174 then (if i = 156 then [[15,420,521,890]] else []) else (if i < 175 then (if i = 174 then [[15,603,847,909]] else []) else (if i = 175 then [[114,603,890,1008]] else []))) else (if i < 188 then (if i < 185 then (if i = 180 then [[114,303,420,890]] else []) else (if i = 185 then [[114,183,603,1008],[114,260,431,847]] else [])) else (if i < 193 then (if i = 188 then [[15,114,859,890]] else []) else (if i = 193 then [[2,15,114,859]] else []))))) else (if i < 226 then (if i < 213 then (if i < 203 then (if i = 199 then [[114,176,420,431]] else []) else (if i < 205 then (if i = 203 then [[114,431,502,847]] else []) else (if i = 205 then [[840,909,1004,1008]] else []))) else (if i < 215 then (if i < 214 then (if i = 213 then [[15,114,420,653],[15,114,164,909]] else []) else (if i = 214 then [[15,370,420,653]] else [])) else (if i < 225 then (if i = 215 then [[114,271,420,909]] else []) else (if i = 225 then [[15,114,847,859]] else [])))) else (if i < 231 then (if i < 228 then (if i = 226 then [[15,19,114,859]] else []) else (if i < 230 then (if i = 228 then [[15,114,127,164]] else []) else (if i = 230 then [[114,127,271,420],[15,127,370,420],[15,114,383,420]] else []))) else (if i < 253 then (if i < 244 then (if i = 231 then [[114,271,383,420],[15,370,383,420]] else []) else (if i = 244 then [[15,176,420,909]] else [])) else (if i < 255 then (if i = 253 then [[114,370,420,1008],[15,374,420,847]] else []) else (if i = 255 then [[15,114,859,909]] else [])))))))

def tab217k5 (i : ℕ) : List (List ℕ) := (if i < 107 then (if i < 59 then (if i < 28 then (if i < 14 then (if i < 9 then (if i < 5 then (if i = 3 then [[420,840,909,1008]] else []) else (if i = 5 then [[15,114,420,890,895]] else [])) else (if i < 12 then (if i = 9 then [[15,114,431,603,840],[15,114,370,420]] else []) else (if i = 12 then [[15,114,127,183,420]] else []))) else (if i < 22 then (if i < 15 then (if i = 14 then [[15,114,320,420,502]] else []) else (if i = 15 then [[15,114,420,502,847]] else [])) else (if i < 24 then (if i = 22 then [[15,114,133,420,840]] else []) else (if i = 24 then [[15,114,603,840,1004]] else [])))) else (if i < 42 then (if i < 36 then (if i < 35 then (if i = 28 then [[15,420,603,840,909]] else []) else (if i = 35 then [[15,420,502,840,890]] else [])) else (if i < 38 then (if i = 36 then [[114,420,431,840,847]] else []) else (if i = 38 then [[15,114,176,420]] else []))) else (if i < 51 then (if i < 47 then (if i = 42 then [[15,114,420,847,895]] else []) else (if i = 47 then [[15,36,114,127,840]] else [])) else (if i < 55 then (if i = 51 then [[15,114,420,431,890]] else []) else (if i = 55 then [[15,603,840,909]] else []))))) else (if i < 83 then (if i < 75 then (if i < 66 then (if i < 61 then (if i = 59 then [[15,127,420,840,890]] else []) else (if i = 61 then [[15,114,183,420,431]] else [])) else (if i < 69 then (if i = 66 then [[114,420,603,840,1008],[15,114,420,890,1004]] else []) else (if i = 69 then [[15,256,420,909]] else []))) else (if i < 81 then (if i < 78 then (if i = 75 then [[15,114,133,420]] else []) else (if i = 78 then [[15,19,114,840,1004]] else [])) else (if i < 82 then (if i = 81 then [[114,127,420,431,840],[15,420,840,847,909]] else []) else (if i = 82 then [[114,420,840,890,1008]] else [])))) else (if i < 93 then (if i < 88 then (if i < 87 then (if i = 83 then [[15,114,431,502,840]] else []) else (if i = 87 then [[15,114,127,420,895]] else [])) else (if i < 89 then (if i = 88 then [[15,420,502,890]] else []) else (if i = 89 then [[114,420,431,847]] else []))) else (if i < 103 then (if i < 98 then (if i = 93 then [[114,603,840,1008]] else []) else (if i = 98 then [[15,114,502,840,1004]] else [])) else (if i < 104 then (if i = 103 then [[15,114,420,847,1004]] else []) else (if i < 106 then (if i = 104 then [[15,114,176,420,847],[15,114,133,420,890]] else []) else (if i = 106 then [[15,114,840,859]] else []))))))) else (if i < 187 then (if i < 140 then (if i < 122 then (if i < 118 then (if i < 117 then (if i = 107 then [[114,256,420,1008],[15,183,420,909]] else []) else (if i = 117 then [[15,127,420,502,840],[15,114,164]] else [])) else (if i < 119 then (if i = 118 then [[15,114,271,420]] else []) else (if i = 119 then [[114,271,420],[15,370,420]] else []))) else (if i < 134 then (if i < 132 then (if i = 122 then [[15,114,127,840,1004]] else []) else (if i = 132 then [[15,19,114,420,840]] else [])) else (if i < 135 then (if i = 134 then [[15,420,847,909],[15,114,603,840,890]] else []) else (if i = 135 then [[114,420,890,1008]] else [])))) else (if i < 160 then (if i < 147 then (if i < 145 then (if i = 140 then [[114,420,502,840,1008]] else []) else (if i = 145 then [[114,183,420,1008]] else [])) else (if i < 159 then (if i = 147 then [[15,114,420,592,840]] else []) else (if i = 159 then [[15,114,264,420,431],[15,114,859],[15,19,114,840]] else []))) else (if i < 171 then (if i < 170 then (if i = 160 then [[15,114,420,603,890]] else []) else (if i = 170 then [[15,114,183,420,603]] else [])) else (if i < 175 then (if i = 171 then [[15,114,431,840,1004],[15,114,603,840,847]] else []) else (if i < 180 then (if i = 175 then [[15,420,431,840,909]] else []) else (if i = 180 then [[15,114,288,420,890]] else [])))))) else (if i < 220 then (if i < 197 then (if i < 192 then (if i < 190 then (if i = 187 then [[15,114,603,890]] else []) else (if i = 190 then [[15,420,840,909,1004]] else [])) else (if i < 196 then (if i = 192 then [[15,36,114,840],[15,114,502,603,840]] else []) else (if i = 196 then [[15,114,420,840,896]] else []))) else (if i < 216 then (if i < 213 then (if i = 197 then [[15,114,420,603,847],[15,114,183,603]] else []) else (if i = 213 then [[15,114,420,847,890]] else [])) else (if i < 217 then (if i = 216 then [[15,114,127,603,840]] else []) else (if i = 217 then [[15,840,909,1004]] else [])))) else (if i < 241 then (if i < 228 then (if i < 224 then (if i = 220 then [[15,114,420,521,840]] else []) else (if i = 224 then [[15,114,603,847]] else [])) else (if i < 230 then (if i = 228 then [[114,420,840,1004,1008]] else []) else (if i = 230 then [[15,114,127,256,420]] else []))) else (if i < 244 then (if i < 243 then (if i = 241 then [[15,114,176,420,840]] else []) else (if i = 243 then [[114,127,420,840,847]] else [])) else (if i < 253 then (if i = 244 then [[15,114,183,420,502]] else []) else (if i < 255 then (if i = 253 then [[15,114,260,420,847]] else []) else (if i = 255 then [[114,840,1004,1008]] else []))))))))

def tab217k6 (i : ℕ) : List (List ℕ) := (if i < 131 then (if i < 91 then (if i < 53 then (if i < 15 then (if i = 11 then [[15,114,840,1004]] else []) else (if i = 15 then [[15,420,840,909]] else [])) else (if i < 78 then (if i = 53 then [[114,420,840,1008]] else []) else (if i = 78 then [[15,114,420,603,840]] else []))) else (if i < 105 then (if i < 94 then (if i = 91 then [[15,114,603,840,1023]] else []) else (if i = 94 then [[15,114,420,840,890]] else [])) else (if i < 119 then (if i = 105 then [[15,114,603,840],[0,15,114,603,840]] else []) else (if i = 119 then [[15,114,256,420]] else [])))) else (if i < 176 then (if i < 152 then (if i < 147 then (if i = 131 then [[15,114,420,840,847]] else []) else (if i = 147 then [[15,114,420,890]] else [])) else (if i < 157 then (if i = 152 then [[15,114,420,502,840]] else []) else (if i = 157 then [[15,114,183,420]] else []))) else (if i < 225 then (if i < 184 then (if i = 176 then [[15,114,127,420,840]] else []) else (if i = 184 then [[15,114,420,847]] else [])) else (if i < 240 then (if i = 225 then [[15,114,420,431,840]] else []) else (if i = 240 then [[15,114,420,840,1004]] else [])))))

def tab217k7 (i : ℕ) : List (List ℕ) := (if i < 65 then (if i = 51 then [[15,114,420,840,1023]] else []) else (if i = 65 then [[15,114,420,840],[0,15,114,420,840]] else []))

def tab217 (k : ℕ) (i : Fin 256) : List (List ℕ) :=
  match k with
  | 2 => tab217k2 i.val
  | 3 => tab217k3 i.val
  | 4 => tab217k4 i.val
  | 5 => tab217k5 i.val
  | 6 => tab217k6 i.val
  | 7 => tab217k7 i.val
  | _ => []

def pairs217 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 5), (0, 8), (0, 9), (3, 1), (3, 2), (3, 5), (3, 8), (3, 9), (4, 1), (4, 2), (4, 5), (4, 8), (4, 9), (6, 1), (6, 2), (6, 5), (6, 8), (6, 9), (7, 1), (7, 2), (7, 5), (7, 8), (7, 9)]

def tab657k3 (i : ℕ) : List (List ℕ) := (if i = 135 then [[183,603,909,1008]] else [])

def tab657k4 (i : ℕ) : List (List ℕ) := (if i < 95 then (if i < 43 then (if i < 35 then (if i = 34 then [[15,502,890,1004]] else []) else (if i = 35 then [[114,431,847,1004]] else [])) else (if i < 49 then (if i = 43 then [[603,840,909,1008]] else []) else (if i = 49 then [[127,431,502,840]] else []))) else (if i < 179 then (if i < 147 then (if i = 95 then [[183,420,909,1008]] else []) else (if i = 147 then [[15,183,603,909]] else [])) else (if i < 185 then (if i = 179 then [[127,420,847,890]] else []) else (if i = 185 then [[114,183,603,1008]] else []))))

def tab657k5 (i : ℕ) : List (List ℕ) := (if i < 132 then (if i < 66 then (if i < 36 then (if i < 22 then (if i < 12 then (if i = 3 then [[420,840,909,1008]] else []) else (if i = 12 then [[15,114,127,183,420]] else [])) else (if i < 35 then (if i = 22 then [[15,114,133,420,840]] else []) else (if i = 35 then [[15,420,502,840,890]] else []))) else (if i < 59 then (if i < 55 then (if i = 36 then [[114,420,431,840,847]] else []) else (if i = 55 then [[15,603,840,909]] else [])) else (if i < 61 then (if i = 59 then [[15,127,420,840,890]] else []) else (if i = 61 then [[15,114,183,420,431]] else [])))) else (if i < 93 then (if i < 82 then (if i < 81 then (if i = 66 then [[15,114,420,890,1004]] else []) else (if i = 81 then [[114,127,420,431,840],[15,420,840,847,909]] else [])) else (if i < 83 then (if i = 82 then [[114,420,840,890,1008]] else []) else (if i = 83 then [[15,114,431,502,840]] else []))) else (if i < 103 then (if i < 98 then (if i = 93 then [[114,603,840,1008]] else []) else (if i = 98 then [[15,114,502,840,1004]] else [])) else (if i < 107 then (if i = 103 then [[15,114,420,847,1004]] else []) else (if i < 117 then (if i = 107 then [[15,183,420,909]] else []) else (if i = 117 then [[15,127,420,502,840]] else [])))))) else (if i < 196 then (if i < 147 then (if i < 140 then (if i < 134 then (if i = 132 then [[15,19,114,420,840]] else []) else (if i = 134 then [[15,114,603,840,890]] else [])) else (if i < 145 then (if i = 140 then [[114,420,502,840,1008]] else []) else (if i = 145 then [[114,183,420,1008]] else []))) else (if i < 175 then (if i < 171 then (if i = 147 then [[15,114,420,592,840]] else []) else (if i = 171 then [[15,114,431,840,1004],[15,114,603,840,847]] else [])) else (if i < 190 then (if i = 175 then [[15,420,431,840,909]] else []) else (if i = 190 then [[15,420,840,909,1004]] else [])))) else (if i < 220 then (if i < 213 then (if i < 197 then (if i = 196 then [[15,114,420,840,896]] else []) else (if i = 197 then [[15,114,183,603]] else [])) else (if i < 216 then (if i = 213 then [[15,114,420,847,890]] else []) else (if i = 216 then [[15,114,127,603,840]] else []))) else (if i < 241 then (if i < 228 then (if i = 220 then [[15,114,420,521,840]] else []) else (if i = 228 then [[114,420,840,1004,1008]] else [])) else (if i < 243 then (if i = 241 then [[15,114,176,420,840]] else []) else (if i < 244 then (if i = 243 then [[114,127,420,840,847]] else []) else (if i = 244 then [[15,114,183,420,502]] else [])))))))

def tab657k6 (i : ℕ) : List (List ℕ) := (if i < 152 then (if i < 94 then (if i < 53 then (if i = 15 then [[15,420,840,909]] else []) else (if i = 53 then [[114,420,840,1008]] else [])) else (if i < 105 then (if i = 94 then [[15,114,420,840,890]] else []) else (if i < 131 then (if i = 105 then [[15,114,603,840]] else []) else (if i = 131 then [[15,114,420,840,847]] else [])))) else (if i < 176 then (if i < 157 then (if i = 152 then [[15,114,420,502,840]] else []) else (if i = 157 then [[15,114,183,420]] else [])) else (if i < 225 then (if i = 176 then [[15,114,127,420,840]] else []) else (if i < 240 then (if i = 225 then [[15,114,420,431,840]] else []) else (if i = 240 then [[15,114,420,840,1004]] else [])))))

def tab657k7 (i : ℕ) : List (List ℕ) := (if i < 65 then (if i = 51 then [[15,114,420,840,1023]] else []) else (if i = 65 then [[15,114,420,840],[0,15,114,420,840]] else []))

def tab657 (k : ℕ) (i : Fin 256) : List (List ℕ) :=
  match k with
  | 3 => tab657k3 i.val
  | 4 => tab657k4 i.val
  | 5 => tab657k5 i.val
  | 6 => tab657k6 i.val
  | 7 => tab657k7 i.val
  | _ => []

def pairs657 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (0, 8), (4, 1), (4, 2), (4, 3), (4, 5), (4, 6), (4, 8), (7, 1), (7, 2), (7, 3), (7, 5), (7, 6), (7, 8), (9, 1), (9, 2), (9, 3), (9, 5), (9, 6), (9, 8)]

def basic4 (prs : List (ℕ × ℕ)) (k : ℕ) (ws : List ℕ) : Bool :=
  decide (ws.length ≤ k+1) && (if ws.length = k+1 then monOK prs ws else sepOK prs ws)

def hard4 (g : ℕ) : Prop := g = 153 ∨ g = 217 ∨ g = 657

theorem triFacts {g : ℕ} (hg : hard4 g) {rs : List ℕ} (hr : rs ∈ cuts4) :
    rs.length = 6 ∧ bitProject rs 1023 = 63 ∧
    (bitProject rs g = 9 ∨ bitProject rs g = 13 ∨ bitProject rs g = 29 ∨ bitProject rs g = 41) := by
  unfold cuts4 at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> decide +kernel
theorem triFullOps {v : ℕ} (h : v < 64) :
    63 &&& v = v ∧ 63 ||| v = 63 ∧ v &&& 63 = v ∧ v ||| 63 = 63 := by
  have all : ∀ w : Fin 64, 63 &&& w.val = w.val ∧ 63 ||| w.val = 63 ∧
      w.val &&& 63 = w.val ∧ w.val ||| 63 = 63 := by decide +kernel
  exact all ⟨v,h⟩

theorem constant4eq {v : ℕ} : burn3 v = true ↔ v = 0 ∨ v = 63 := by simp [burn3]

theorem bburn {a b z : ℕ} (hz : z ∈ bop a b) :
    burn3 a = true → burn3 b = true → burn3 z = true := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  intro ha hb
  rcases constant4eq.mp ha with rfl | rfl <;> rcases constant4eq.mp hb with rfl | rfl <;>
    rcases hz with rfl | rfl <;> decide

theorem bcheap {a b z : ℕ} (ha : a < 64) (hb : b < 64) (hz : z ∈ bop a b)
    (hc : burn3 a = true ∨ burn3 b = true ∨ a = b) :
    z ∈ insert a (insert b ({0,63} : Finset ℕ)) := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  have ⟨ha1,ha2,ha3,ha4⟩ := triFullOps ha
  have ⟨hb1,hb2,hb3,hb4⟩ := triFullOps hb
  rcases hc with ca | cb | rfl
  · rcases constant4eq.mp ca with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all
  · rcases constant4eq.mp cb with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all
  · rcases hz with rfl | rfl <;> simp

theorem bpBin (rs : List ℕ) (hr : rs ∈ cuts4) (a b z : ℕ) (hz : z ∈ bop a b) :
    bitProject rs z ∈ bop (bitProject rs a) (bitProject rs b) ∧
    (burn3 (bitProject rs a) = true → burn3 (bitProject rs b) = true →
      burn3 (bitProject rs z) = true) ∧
    ((burn3 (bitProject rs a) = true ∨ burn3 (bitProject rs b) = true ∨
      bitProject rs a = bitProject rs b) →
      bitProject rs z ∈ insert (bitProject rs a) (insert (bitProject rs b) ({0,63} : Finset ℕ))) := by
  have hm : bitProject rs z ∈ bop (bitProject rs a) (bitProject rs b) := by
    simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inl (bpAnd ..)
    · exact Or.inr (bpOr ..)
  have br : ∀ x, bitProject rs x < 64 := fun x => by simpa [(triFacts (g := 153) (Or.inl rfl) hr).1] using bpBound rs x
  exact ⟨hm,bburn hm,bcheap (br a) (br b) hm⟩

theorem bpUnary (rs : List ℕ) (hr : rs ∈ cuts4) (a z : ℕ) (hz : z ∈ uop 1023 a) :
    bitProject rs z ∈ uop 63 (bitProject rs a) ∧
    (burn3 (bitProject rs a) = true → bitProject rs z ∈ ({0,63} : Finset ℕ)) := by
  simp only [uop,Finset.mem_singleton] at hz ⊢
  rw [hz,bpXor,(triFacts (g := 153) (Or.inl rfl) hr).2.1]
  refine ⟨rfl,?_⟩
  intro h
  rcases constant4eq.mp h with he | he <;> rw [he] <;> decide +kernel

def raw3 : Finset ℕ := {0,63,7,26,52}

theorem raw3_iff {a : ℕ} : src3 a = true ↔ a ∈ raw3 := by simp [src3,raw3,or_assoc]

def canSingle (x : ℕ) : Prop :=
    (∃ a ∈ raw3, x ∈ uop 63 a) ∨ ∃ a ∈ raw3, ∃ b ∈ raw3, a ≠ b ∧ x ∈ bop a b

theorem cheapSingle {a : ℕ} (ha : a < 64) (hs : src3 a = false) (he : easy3 a = true) :
    canSingle a := by
  have good : ∀ v : Fin 64, src3 v.val = false → easy3 v.val = true → canSingle v.val := by
    unfold canSingle
    decide +kernel
  exact good ⟨a,ha⟩ hs he

theorem singleReplay {g d : ℕ} (vs : List ℕ) (hv : ∀ w ∈ vs, w < 64)
    (he : vs.all easy3 = true) (av : Finset ℕ) (ha : raw3 ⊆ av)
    (h : build bop (uop 63) g d (av ∪ vs.toFinset)) :
    build bop (uop 63) g (d + vs.countP (fun x => !src3 x)) av := by
  induction vs generalizing av with
  | nil => simpa using h
  | cons x xs ih =>
    have he' := Bool.and_eq_true_iff.mp (show (easy3 x && xs.all easy3) = true from he)
    have hv' : ∀ y ∈ xs, y < 64 := fun y hy => hv y (List.mem_cons_of_mem _ hy)
    have heq : av ∪ (x :: xs).toFinset = insert x av ∪ xs.toFinset := by
      ext z
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [heq] at h
    have tail := ih hv' he'.2 (insert x av) (ha.trans (Finset.subset_insert _ _)) h
    cases hh : src3 x with
    | true =>
      have hx := ha (raw3_iff.mp hh)
      rw [Finset.insert_eq_of_mem hx] at tail
      simpa [hh,Nat.add_assoc] using tail
    | false =>
      obtain hu | hb := cheapSingle (hv x (by simp)) hh he'.1
      · obtain ⟨a,hm,ho⟩ := hu
        simpa [hh,Nat.add_assoc] using (show build bop (uop 63) g ((d + xs.countP (fun y => !src3 y)) + 1) av from
          Or.inr (Or.inr ⟨a,ha hm,x,ho,tail⟩))
      · obtain ⟨a,hm,b,hn,ne,ho⟩ := hb
        simpa [hh,Nat.add_assoc] using (show build bop (uop 63) g ((d + xs.countP (fun y => !src3 y)) + 1) av from
          Or.inr (Or.inl ⟨a,ha hm,b,ha hn,ne,x,ho,tail⟩))

theorem hard3 {g : ℕ} (hg : g = 9 ∨ g = 13 ∨ g = 29 ∨ g = 41) :
    ¬ build bop (uop 63) g (bound3 g) raw3 := by
  rcases hg with rfl | rfl | rfl | rfl
  · exact threeNo9
  · exact threeNo13
  · exact threeNo29
  · exact threeNo41

theorem extra4_sound {g : ℕ} (hg : hard4 g) (k : ℕ) (ws : List ℕ) (hw : ws.Nodup)
    (h : live bop (uop 1023) g k ws.toFinset) : extra4 g k ws = true := by
  simp only [extra4, Bool.not_eq_true', List.any_eq_false]
  intro rs hr hn
  obtain ⟨hl,_,ht⟩ := triFacts hg hr
  let p := bitProject rs
  let c := fun w => burn3 (p w)
  let vs := ws.map p
  change (vs.all easy3 && decide (vs.countP (fun x => !src3 x) + k ≤ bound3 (p g) + vs.countP burn3)) = true at hn
  obtain ⟨he,hk⟩ := Bool.and_eq_true_iff.mp hn
  have hk' := of_decide_eq_true hk
  have hc : c g = false := by
    change burn3 (bitProject rs g) = false
    rcases ht with ht | ht | ht | ht <;> rw [ht] <;> decide
  have ha : ({0,63} : Finset ℕ) ⊆ raw3 ∪ vs.toFinset := by
    intro w hh
    apply Finset.mem_union_left
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> decide
  have hp : ∀ w ∈ ws.toFinset, p w ∈ raw3 ∪ vs.toFinset := by
    intro w hh
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hh)))
  obtain ⟨d,hd,hb⟩ := liveProject p c {0,63} g hc (bpBin rs hr) (bpUnary rs hr) h _ ha hp
  have hv : ∀ v ∈ vs, v < 64 := by
    intro v hm
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hm
    simpa [p,hl] using bpBound rs w
  have res := singleReplay vs hv he raw3 (fun _ hh => hh) hb
  have pc : price c ws.toFinset = vs.countP burn3 := by
    rw [priceCount c ws hw]
    simp [vs,c,Function.comp_def]
  rw [pc] at hd
  have lim : d + vs.countP (fun x => !src3 x) ≤ bound3 (p g) := by omega
  exact hard3 ht (build_mono res _ lim)

def doSmall (tab : ℕ → Fin 256 → List (List ℕ)) (g : ℕ) (basic extra : ℕ → List ℕ → Bool) : Bool :=
  (List.range 7).all fun k => (List.range 256).all fun i =>
    (tab (k+1) (Fin.ofNat 256 i)).all (checkNode 1023 g tab basic extra k)

theorem readSmall {tab g basic extra} (h : doSmall tab g basic extra = true)
    (k : Fin 7) (i : Fin 256) :
    (tab (k.val+1) i).all (checkNode 1023 g tab basic extra k.val) = true := by
  obtain hs := List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  obtain ht := List.all_eq_true.mp hs i.val (List.mem_range.mpr i.isLt)
  simpa using ht

set_option maxRecDepth 100000 in
theorem boolCheck153 : doSmall tab153 153 (basic4 pairs153) (extra4 153) = true := by decide +kernel

theorem closed153 : ∀ k : Fin 7, ∀ i : Fin 256, (tab153 (k.val+1) i).all
    (checkNode 1023 153 tab153 (basic4 pairs153) (extra4 153) k.val) = true := readSmall boolCheck153

theorem roots153 : [0,1023,15,114,420,840].sublists.all
    (checkMove tab153 (basic4 pairs153) (extra4 153) 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem boolCheck217 : doSmall tab217 217 (basic4 pairs217) (extra4 217) = true := by decide +kernel

theorem closed217 : ∀ k : Fin 7, ∀ i : Fin 256, (tab217 (k.val+1) i).all
    (checkNode 1023 217 tab217 (basic4 pairs217) (extra4 217) k.val) = true := readSmall boolCheck217

theorem roots217 : [0,1023,15,114,420,840].sublists.all
    (checkMove tab217 (basic4 pairs217) (extra4 217) 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem boolCheck657 : doSmall tab657 657 (basic4 pairs657) (extra4 657) = true := by decide +kernel

theorem closed657 : ∀ k : Fin 7, ∀ i : Fin 256, (tab657 (k.val+1) i).all
    (checkNode 1023 657 tab657 (basic4 pairs657) (extra4 657) k.val) = true := readSmall boolCheck657

theorem roots657 : [0,1023,15,114,420,840].sublists.all
    (checkMove tab657 (basic4 pairs657) (extra4 657) 7) = true := by decide +kernel

theorem basic4_sound {g : ℕ} {prs : List (ℕ × ℕ)}
    (ho : ∀ pq ∈ prs, g.testBit pq.1 = true ∧ g.testBit pq.2 = false)
    (hh : ∀ pq ∈ prs, Dpq pq g)
    (hm : ∀ pq ∈ prs, (1023 : ℕ).testBit pq.1 = true ∧ (1023 : ℕ).testBit pq.2 = true)
    (k : ℕ) (ws : List ℕ) (hn : ws.Nodup)
    (h : live bop (uopN 1023 true) g k ws.toFinset) : basic4 prs k ws = true := by
  have hcard := live_card h
  rw [List.toFinset_card_of_nodup hn] at hcard
  simp only [basic4, Bool.and_eq_true]
  refine ⟨decide_eq_true hcard, ?_⟩
  change (if ws.length = k+1 then monOK prs ws else sepOK prs ws) = true
  split
  · rename_i equal
    exact mon_of_live g 1023 prs true ho hn h (.inr equal)
  · apply sep_of_live g 1023 prs true hh _ h
    intro pq hp
    obtain ⟨a,b⟩ := hm pq hp
    rw [a,b]

theorem fourAlt153 : ¬ build bop (uop 1023) 153 7 ({0,1023,15,114,420,840} : Finset ℕ) := by
  have hg : hard4 153 := by unfold hard4; decide
  have hx := rootDenies (M := 1023) (T := 153) (K := 7)
    tab153 (basic4 pairs153) (extra4 153) [0,1023,15,114,420,840] (by decide)
    (basic4_sound (by decide +kernel) (by unfold Dpq; decide +kernel) (by decide +kernel))
    (extra4_sound hg)
    (by intro i; rfl)
    (fun k hk i => closed153 ⟨k,hk⟩ i)
    roots153
  have e : [0,1023,15,114,420,840].toFinset = ({0,1023,15,114,420,840} : Finset ℕ) := by decide +kernel
  rw [e] at hx
  exact hx

theorem fourAlt217 : ¬ build bop (uop 1023) 217 7 ({0,1023,15,114,420,840} : Finset ℕ) := by
  have hg : hard4 217 := by unfold hard4; decide
  have hx := rootDenies (M := 1023) (T := 217) (K := 7)
    tab217 (basic4 pairs217) (extra4 217) [0,1023,15,114,420,840] (by decide)
    (basic4_sound (by decide +kernel) (by unfold Dpq; decide +kernel) (by decide +kernel))
    (extra4_sound hg)
    (by intro i; rfl)
    (fun k hk i => closed217 ⟨k,hk⟩ i)
    roots217
  have e : [0,1023,15,114,420,840].toFinset = ({0,1023,15,114,420,840} : Finset ℕ) := by decide +kernel
  rw [e] at hx
  exact hx

theorem fourAlt657 : ¬ build bop (uop 1023) 657 7 ({0,1023,15,114,420,840} : Finset ℕ) := by
  have hg : hard4 657 := by unfold hard4; decide
  have hx := rootDenies (M := 1023) (T := 657) (K := 7)
    tab657 (basic4 pairs657) (extra4 657) [0,1023,15,114,420,840] (by decide)
    (basic4_sound (by decide +kernel) (by unfold Dpq; decide +kernel) (by decide +kernel))
    (extra4_sound hg)
    (by intro i; rfl)
    (fun k hk i => closed657 ⟨k,hk⟩ i)
    roots657
  have e : [0,1023,15,114,420,840].toFinset = ({0,1023,15,114,420,840} : Finset ℕ) := by decide +kernel
  rw [e] at hx
  exact hx

end PEqualNP.Outside.L_meta_55999_not_aux.Three

namespace PEqualNP.Outside.L_meta_55999_not_aux
open PEqualNP.Outside.L_meta_55999_not_aux.Search
open PEqualNP.Outside.L_meta_55999_not_aux.Four
theorem live5_prune_sound (k : ℕ) (ws : List ℕ) (hw : ws.Nodup)
    (h : live bop (uop 32767) 4913 k ws.toFinset) : projectionCheck k ws = true := by
  simp only [projectionCheck, Bool.not_eq_true', List.any_eq_false]
  intro rs hr
  obtain ⟨hl,_,ht⟩ := bpFacts hr
  let p := bitProject rs
  let c := fun w => isConst4 (p w)
  let vs := ws.map p
  have hc : c 4913 = false := by
    change isConst4 (bitProject rs 4913) = false
    rcases ht with ht | ht | ht <;> rw [ht] <;> decide
  have ha : ({0,1023} : Finset ℕ) ⊆ raw4 ∪ vs.toFinset := by
    intro a h
    apply Finset.mem_union_left
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> decide
  have hp : ∀ w ∈ ws.toFinset, p w ∈ raw4 ∪ vs.toFinset := by
    intro w hw
    apply Finset.mem_union_right
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hw))
  obtain ⟨d,hd,hb⟩ := liveProject p c {0,1023} 4913 hc (bpBin rs hr) (bpUnary rs hr) h
    (raw4 ∪ vs.toFinset) ha hp
  have hv : ∀ v ∈ vs, v < 1024 := by
    intro v hh
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hh
    simpa [p,hl] using bpBound rs w
  have hb' := fourReplay hv hb
  have hhard : ¬ build bop (uop 1023) (p 4913) 7 raw4 := by
    change ¬ build bop (uop 1023) (bitProject rs 4913) 7 raw4
    rcases ht with ht | ht | ht
    · rw [ht]; exact Three.fourAlt153
    · rw [ht]; exact Three.fourAlt217
    · rw [ht]; exact Three.fourAlt657
  have hd' : ¬ d + (vs.flatMap coneAt).eraseDups.length ≤ 7 := fun le =>
    hhard (build_mono hb' 7 le)
  have hcc : price c ws.toFinset = vs.countP isConst4 := by
    rw [priceCount c ws hw]
    simp [vs,c,Function.comp_def]
  rw [hcc] at hd
  suffices hh : prunedAt k ws rs = false by simp [hh]
  change (if k > 7 + vs.countP isConst4 then false else
    decide ((vs.flatMap coneAt).eraseDups.length + k ≤ 7 + vs.countP isConst4)) = false
  split
  · rfl
  · simp only [decide_eq_false_iff_not]
    omega

theorem testBit1024 (x i : ℕ) : (x % 1024).testBit i = (decide (i < 10) && x.testBit i) := Nat.testBit_mod_two_pow x 10 i
theorem testBit2 (x i : ℕ) : (x % 2).testBit i = (decide (i < 1) && x.testBit i) := Nat.testBit_mod_two_pow x 1 i
def cut0 (w : ℕ) : ℕ := (((w >>> 5) &&& 1023)) % 1024
def cut1 (w : ℕ) : ℕ := (((w >>> 0) &&& 1) ||| ((w >>> 1) &&& 14) ||| ((w >>> 5) &&& 1008)) % 1024
def cut2 (w : ℕ) : ℕ := (((w >>> 0) &&& 3) ||| ((w >>> 1) &&& 28) ||| ((w >>> 2) &&& 96) ||| ((w >>> 5) &&& 896)) % 1024
def cut3 (w : ℕ) : ℕ := (((w >>> 0) &&& 7) ||| ((w >>> 1) &&& 56) ||| ((w >>> 2) &&& 192) ||| ((w >>> 3) &&& 256) ||| ((w >>> 5) &&& 512)) % 1024
def cut4 (w : ℕ) : ℕ := (((w >>> 0) &&& 15) ||| ((w >>> 1) &&& 112) ||| ((w >>> 2) &&& 384) ||| ((w >>> 3) &&& 512)) % 1024
theorem cut0_eq (w : ℕ) : cut0 w = bitProject [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · interval_cases i <;> simp [cut0, bitProject, Nat.testBit_bit_succ,
      testBit1024, testBit2, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_or] <;> simp [testBit2, Nat.testBit_eq_decide_div_mod_eq]
  · have hp : (2 : ℕ)^10 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) (Nat.le_of_not_gt hi)
    unfold cut0
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide : (0 : ℕ) < 1024)) hp)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (bpBound _ _) hp)).symm

theorem cut1_eq (w : ℕ) : cut1 w = bitProject [0, 2, 3, 4, 9, 10, 11, 12, 13, 14] w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · interval_cases i <;> simp [cut1, bitProject, Nat.testBit_bit_succ,
      testBit1024, testBit2, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_or] <;> simp [testBit2, Nat.testBit_eq_decide_div_mod_eq]
  · have hp : (2 : ℕ)^10 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) (Nat.le_of_not_gt hi)
    unfold cut1
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide : (0 : ℕ) < 1024)) hp)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (bpBound _ _) hp)).symm

theorem cut2_eq (w : ℕ) : cut2 w = bitProject [0, 1, 3, 4, 5, 7, 8, 12, 13, 14] w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · interval_cases i <;> simp [cut2, bitProject, Nat.testBit_bit_succ,
      testBit1024, testBit2, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_or] <;> simp [testBit2, Nat.testBit_eq_decide_div_mod_eq]
  · have hp : (2 : ℕ)^10 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) (Nat.le_of_not_gt hi)
    unfold cut2
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide : (0 : ℕ) < 1024)) hp)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (bpBound _ _) hp)).symm

theorem cut3_eq (w : ℕ) : cut3 w = bitProject [0, 1, 2, 4, 5, 6, 8, 9, 11, 14] w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · interval_cases i <;> simp [cut3, bitProject, Nat.testBit_bit_succ,
      testBit1024, testBit2, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_or] <;> simp [testBit2, Nat.testBit_eq_decide_div_mod_eq]
  · have hp : (2 : ℕ)^10 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) (Nat.le_of_not_gt hi)
    unfold cut3
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide : (0 : ℕ) < 1024)) hp)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (bpBound _ _) hp)).symm

theorem cut4_eq (w : ℕ) : cut4 w = bitProject [0, 1, 2, 3, 5, 6, 7, 9, 10, 12] w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · interval_cases i <;> simp [cut4, bitProject, Nat.testBit_bit_succ,
      testBit1024, testBit2, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_or] <;> simp [testBit2, Nat.testBit_eq_decide_div_mod_eq]
  · have hp : (2 : ℕ)^10 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) (Nat.le_of_not_gt hi)
    unfold cut4
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide : (0 : ℕ) < 1024)) hp)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (bpBound _ _) hp)).symm

def cheapProjectTest (k : ℕ) (v : List ℕ) : Bool :=
  let total := 7 + v.countP isConst4
  if k > total then false else (v.flatMap coneAt).eraseDups.length + k ≤ total

def projectionCheckFast (k : ℕ) (ws : List ℕ) : Bool :=
  !(cheapProjectTest k (ws.map cut0) ||
    cheapProjectTest k (ws.map cut1) ||
    cheapProjectTest k (ws.map cut2) ||
    cheapProjectTest k (ws.map cut3) ||
    cheapProjectTest k (ws.map cut4))

theorem projectionCheckFast_eq (k : ℕ) (ws : List ℕ) :
    projectionCheckFast k ws = projectionCheck k ws := by
  simp [projectionCheckFast, projectionCheck, projections, List.any_cons, prunedAt,
    cheapProjectTest, funext cut0_eq, funext cut1_eq, funext cut2_eq, funext cut3_eq,
    funext cut4_eq, Bool.or_assoc]

theorem live5_fast_sound (k : ℕ) (ws : List ℕ) (hw : ws.Nodup)
    (h : live bop (uop 32767) 4913 k ws.toFinset) : projectionCheckFast k ws = true := by
  rw [projectionCheckFast_eq]
  exact live5_prune_sound k ws hw h
end PEqualNP.Outside.L_meta_55999_not_aux

namespace PEqualNP.Outside.L_meta_55999_not_aux.Buckets

def w0 : ℕ := 3652

def w1 : ℕ := 482

def w2 : ℕ := 13448

def w3 : ℕ := 26896

def w4 : ℕ := 16076

def w5 : ℕ := 3679

def w6 : ℕ := 32152

def w7 : ℕ := 13802

def w8 : ℕ := 4070

def w9 : ℕ := 28500

def w10 : ℕ := 27122

def w11 : ℕ := 13471

def w12 : ℕ := 26911

def w13 : ℕ := 27135

def w14 : ℕ := 32285

def w15 : ℕ := 19319

def w16 : ℕ := 32159

def w17 : ℕ := 32250

def w18 : ℕ := 28511

def w19 : ℕ := 16095

def w20 : ℕ := 16366

def w21 : ℕ := 5645

def w22 : ℕ := 32736

def w23 : ℕ := 18965

def w24 : ℕ := 16691

def w25 : ℕ := 28662

def w26 : ℕ := 29115

def w27 : ℕ := 32732

def w28 : ℕ := 5871

def w29 : ℕ := 4095

def w30 : ℕ := 32256

def w31 : ℕ := 13823

def w32 : ℕ := 4267

def w33 : ℕ := 5632

def w34 : ℕ := 10734

def w35 : ℕ := 26931

def w36 : ℕ := 10252

def w37 : ℕ := 10722

def w38 : ℕ := 28697

def w39 : ℕ := 10463

def w40 : ℕ := 5856

def w41 : ℕ := 19296

def w42 : ℕ := 5663

def w43 : ℕ := 10432

def w44 : ℕ := 10271

def w45 : ℕ := 29088

def w46 : ℕ := 10240

def w47 : ℕ := 1098

def w48 : ℕ := 10444

def w49 : ℕ := 5836

def w50 : ℕ := 3096

def w51 : ℕ := 2130

def w52 : ℕ := 13965

def w53 : ℕ := 16401

def w54 : ℕ := 15578

def w55 : ℕ := 27920

def w56 : ℕ := 27413

def w57 : ℕ := 20053

def w58 : ℕ := 10450

def w59 : ℕ := 10751

def w60 : ℕ := 13788

def w61 : ℕ := 16703

def w62 : ℕ := 22033

def w63 : ℕ := 32324

def t0 : List ℕ := [w9,w6]

def t1 : List ℕ := [w3,w6]

def t2 : List ℕ := [w2,w3]

def t3 : List ℕ := [w3,w9]

def t4 : List ℕ := [w3,w10]

def t5 : List ℕ := [w2,w13]

def t6 : List ℕ := [w4,w3]

def t7 : List ℕ := [w12,w13]

def t8 : List ℕ := [w6,w14]

def t9 : List ℕ := [w3,w17]

def t10 : List ℕ := [w2,w10]

def t11 : List ℕ := [w3,w12]

def t12 : List ℕ := [w3,w27]

def t13 : List ℕ := [w2,w12]

def t14 : List ℕ := [w3,w16]

def t15 : List ℕ := [w3,w14]

def t16 : List ℕ := [w12,w14]

def t17 : List ℕ := [w3,w13]

def t18 : List ℕ := [w3,w30]

def t19 : List ℕ := [w2,w20]

def t20 : List ℕ := [w14,w22]

def t21 : List ℕ := [w3,w25]

def t22 : List ℕ := [w10,w17]

def t23 : List ℕ := [w10,w13]

def t24 : List ℕ := [w23,w3]

def t25 : List ℕ := [w11,w3]

def t26 : List ℕ := [w12,w10]

def t27 : List ℕ := [w6,w17]

def t28 : List ℕ := [w12,w16]

def t29 : List ℕ := [w10,w25]

def t30 : List ℕ := [w12,w18]

def t31 : List ℕ := [w10,w22]

def t32 : List ℕ := [w0,w2,w3]

def t33 : List ℕ := [w0,w3,w6]

def t34 : List ℕ := [w9,w6,w14]

def t35 : List ℕ := [w2,w12,w13]

def t36 : List ℕ := [w2,w3,w9]

def t37 : List ℕ := [w2,w3,w10]

def t38 : List ℕ := [w2,w4,w3]

def t39 : List ℕ := [w3,w6,w17]

def t40 : List ℕ := [w3,w6,w14]

def t41 : List ℕ := [w0,w2,w13]

def t42 : List ℕ := [w0,w3,w17]

def t43 : List ℕ := [w2,w3,w13]

def t44 : List ℕ := [w3,w6,w16]

def t45 : List ℕ := [w9,w6,w22]

def t46 : List ℕ := [w2,w3,w12]

def t47 : List ℕ := [w2,w3,w14]

def t48 : List ℕ := [w11,w7,w3]

def t49 : List ℕ := [w4,w3,w10]

def t50 : List ℕ := [w3,w9,w14]

def t51 : List ℕ := [w3,w6,w27]

def t52 : List ℕ := [w6,w14,w22]

def t53 : List ℕ := [w2,w12,w14]

def t54 : List ℕ := [w2,w10,w13]

def t55 : List ℕ := [w2,w10,w17]

def t56 : List ℕ := [w0,w2,w12,w13]

def b3g0 (i : ℕ) : List (List ℕ) :=
  (if i < 4 then [] else (if i < 6 then (if i < 5 then [[476,w47,w3]] else []) else []))

def b3g2 (i : ℕ) : List (List ℕ) :=
  (if i < 20 then [] else (if i < 22 then (if i < 21 then [] else [[11999,15583,w20],[12270,15854,w19]]) else []))

def b3g3 (i : ℕ) : List (List ℕ) :=
  (if i < 28 then [] else (if i < 30 then (if i < 29 then [[476,3162,w3]] else []) else []))

def b3g7 (i : ℕ) : List (List ℕ) :=
  (if i < 60 then [] else (if i < 62 then [] else (if i < 63 then [[w5,w34,15566]] else [])))

def b3g9 (i : ℕ) : List (List ℕ) :=
  (if i < 76 then (if i < 74 then (if i < 73 then [[w0,8394,15871]] else []) else []) else [])

def b3g14 (i : ℕ) : List (List ℕ) :=
  (if i < 116 then (if i < 114 then [] else (if i < 115 then [[3162,3462,w3]] else [])) else [])

def b3g16 (i : ℕ) : List (List ℕ) :=
  (if i < 132 then (if i < 130 then (if i < 129 then [[511,w47,w49]] else []) else []) else (if i < 134 then (if i < 133 then [[w48,w7,w45]] else []) else []))

def b3g18 (i : ℕ) : List (List ℕ) :=
  (if i < 148 then (if i < 146 then (if i < 145 then [[2126,12287,w2]] else []) else []) else [])

def b3g21 (i : ℕ) : List (List ℕ) :=
  (if i < 172 then (if i < 170 then [] else (if i < 171 then [[511,w47,w35]] else [])) else [])

def b3g22 (i : ℕ) : List (List ℕ) :=
  (if i < 180 then [] else (if i < 182 then (if i < 181 then [[w0,w41,w62]] else []) else []))

def b3g23 (i : ℕ) : List (List ℕ) :=
  (if i < 188 then (if i < 186 then (if i < 185 then [[w0,w23,22304]] else []) else []) else [])

def b3g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then (if i < 194 then (if i < 193 then [[w5,w48,w23]] else []) else []) else [])

def b3g26 (i : ℕ) : List (List ℕ) :=
  (if i < 212 then (if i < 210 then (if i < 209 then [[511,11338,w4],[w47,w59,w4]] else []) else []) else (if i < 214 then [] else (if i < 215 then [[w5,w7,22323]] else [])))

def b3g27 (i : ℕ) : List (List ℕ) :=
  (if i < 220 then (if i < 218 then (if i < 217 then [[3146,w59,w4]] else []) else []) else [])

def b3g30 (i : ℕ) : List (List ℕ) :=
  (if i < 244 then (if i < 242 then (if i < 241 then [[w39,11746,w4],[w37,11487,w4]] else []) else []) else [])

def b3g31 (i : ℕ) : List (List ℕ) :=
  (if i < 252 then [] else (if i < 254 then (if i < 253 then [[w44,11758,w4],[w34,11295,w4]] else []) else (if i < 255 then [[3487,w0,w56]] else [])))

def b3 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then b3g0 i else []) else (if (i / 8) < 3 then b3g2 i else b3g3 i)) else (if (i / 8) < 6 then [] else (if (i / 8) < 7 then [] else b3g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then [] else b3g9 i) else []) else (if (i / 8) < 14 then [] else (if (i / 8) < 15 then b3g14 i else [])))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then b3g16 i else []) else (if (i / 8) < 19 then b3g18 i else [])) else (if (i / 8) < 22 then (if (i / 8) < 21 then [] else b3g21 i) else (if (i / 8) < 23 then b3g22 i else b3g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b3g24 i else []) else (if (i / 8) < 27 then b3g26 i else b3g27 i)) else (if (i / 8) < 30 then [] else (if (i / 8) < 31 then b3g30 i else b3g31 i)))))

def b4g0 (i : ℕ) : List (List ℕ) :=
  (if i < 4 then (if i < 2 then (if i < 1 then [[511,w47,w4,w13],[w0,w48,w34,w11],[w5,w15,w13,w38]] else []) else (if i < 3 then [[w0,w42,6114,w15],[w0,w39,w4,w23]] else [])) else (if i < 6 then (if i < 5 then [[31,w0,w48,w23],[w5,w36,w2,w62]] else [[w5,w2,23049,w3],[w8,w44,w4,w23],[w39,w2,w20,w25]]) else (if i < 7 then [[31,w0,5418,22335],[w5,w59,15850,w4]] else [[w5,w34,w2,w62]])))

def b4g1 (i : ℕ) : List (List ℕ) :=
  (if i < 12 then (if i < 10 then (if i < 9 then [[w0,w39,w2,22045]] else []) else (if i < 11 then [[31,w7,w3,28707],[w0,w7,16672,w13],[w5,w34,w2,22515]] else [w5::w34::t10])) else (if i < 14 then (if i < 13 then [[204,w0,w37,w11],[w0,w42,6114,w2]] else [[31,w8,w21,w54]]) else (if i < 15 then [615::w32::t20,[w0,w11,w53,w13]] else [[511,w47,w4,27994]])))

def b4g2 (i : ℕ) : List (List ℕ) :=
  (if i < 20 then (if i < 18 then (if i < 17 then [[w5,w2,w62]] else []) else (if i < 19 then [[w1,w0,w11,22323],[w0,w33,w7,w41]] else [[w1,w5,w2,w62]])) else (if i < 22 then (if i < 21 then [[204,w0,w44,w7],[w5,w33,8166,w2]] else [[w5,w43,w11,w20],[w8,w49,w7,w22],[w8,w36,w7,w19]]) else (if i < 23 then [] else [[w8,w40,w7,w19]])))

def b4g3 (i : ℕ) : List (List ℕ) :=
  (if i < 28 then (if i < 26 then (if i < 25 then [[31,w0,w43,27349],[w5,w7,w24,w13]] else [[31,w4,w3,29189]]) else (if i < 27 then [[31,w0,w7,22323],[31,w57,w10,29849],[w0,w33,w11,w23]] else [])) else (if i < 30 then (if i < 29 then [] else [[31,w1,w24,27994]]) else (if i < 31 then [[w59,11871,w7,w4]] else [])))

def b4g4 (i : ℕ) : List (List ℕ) :=
  (if i < 36 then (if i < 34 then (if i < 33 then [[w0,w43,w39,w23],[w5,w21,w11,w20]] else []) else (if i < 35 then [[w8,w4,w41,w13]] else [])) else (if i < 38 then [] else (if i < 39 then [[w1,w5,w49,w31],[w0,w39,w2,w53]] else [[351,w55,w25,w6],[502,w55,w18,w6],[511,w55,w9,32154],[511,w55,28502,w6],511::27922::t0])))

def b4g5 (i : ℕ) : List (List ℕ) :=
  (if i < 44 then (if i < 42 then (if i < 41 then [[511,w0,9354,w13],[w0,w36,w34,w41],[w5,w48,w7,w13]] else [[w5,w34,15854,w4]]) else (if i < 43 then [[31,w8,w49,w31],[w5,w34,w4,w16]] else [[w0,w39,w20,w6],[w0,w34,w19,w6]])) else (if i < 46 then (if i < 45 then [[31,w1,11990,w54],[w0,w33,w11,14314],[w0,w33,w7,13983]] else [[w5,w49,w11,w14],[w5,w11,w4,22045],[w8,w39,w4,w17]]) else (if i < 47 then [[w5,w4,w23,w13]] else [[340,w1,615,w18]])))

def b4g6 (i : ℕ) : List (List ℕ) :=
  (if i < 52 then (if i < 50 then [] else (if i < 51 then [[476,w5,w7,w3]] else [])) else (if i < 54 then (if i < 53 then [[31,w8,w58,w54],[w0,w48,w37,w11],[w5,w34,w2,w24]] else [[31,35,w1,27955],[31,35,1506,w35],[31,w1,1059,w35],[35,w1,1055,w35]]) else (if i < 55 then [[511,3140,13450,w13],511::3142::t5,[w0,w7,22335,w22]] else [])))

def b4g7 (i : ℕ) : List (List ℕ) :=
  (if i < 60 then (if i < 58 then (if i < 57 then [[w0,w39,w37,15560],[w0,w39,w23]] else [511::3162::t6]) else (if i < 59 then [[w0,w11,22515,w14]] else [[w0,w21,w39,w7]])) else (if i < 62 then (if i < 61 then [[w0,w44,w48,w7]] else [[31,w1,3107,w35],w39::11999::t19]) else (if i < 63 then [] else [w0::w54::t18,[w8,w7,w35,w22]])))

def b4g8 (i : ℕ) : List (List ℕ) :=
  (if i < 68 then (if i < 66 then (if i < 65 then [] else [[w0,w7,22304,w3]]) else (if i < 67 then [[31,340,615,w25],[31,w1,w48,27935],[31,w1,11468,w12],[31,w25,w6,32427],[w1,1055,w48,w12],[w0,w40,w34,w11]] else [[w0,w7,22304,w10],[w39,w2,w20,w9]])) else (if i < 70 then (if i < 69 then [[w0,w11,w62,w12],[w0,w23,w41,w13],[w5,w48,w34,w2]] else [[31,1506,w48,w10],[31,w4,23049,w3],[w0,w11,w62,w3],[w39,w7,w4,w25]]) else (if i < 71 then [[w44,w34,w2,w26]] else [[31,w0,w39,w23]])))

def b4g9 (i : ℕ) : List (List ℕ) :=
  (if i < 76 then (if i < 74 then (if i < 73 then [[w0,w44,w34,15500],[w5,w48,w7,w12]] else [[31,901,w0,w56],[w5,w48,w7,w3]]) else (if i < 75 then [] else [[w5,w48,w7,w10]])) else (if i < 78 then (if i < 77 then [[31,w58,11990,w7],[511,615,w18,w25]] else []) else (if i < 79 then [[3487,3578,w0,w3]] else [])))

def b4g10 (i : ℕ) : List (List ℕ) :=
  (if i < 84 then (if i < 82 then (if i < 81 then [[204,w5,w37,w2],[w1,w5,w31,w35]] else []) else (if i < 83 then [[w0,w2,w19,w62],[w0,w2,w20,22304],[w0,w7,18784,w13],[w5,w2,w53,w13]] else [])) else (if i < 86 then (if i < 85 then [[31,w8,w31,w35]] else [[w0,w39,w7,w19],[w0,w34,w7,w19]]) else (if i < 87 then [[w1,w5,w2,22323],[511,517,w9,w16],3487::w0::t24,[w42,6114,w2,w26]] else [[31,w54,w3,w38],[351,4105,w2,31001],[w5,w11,w35,w14]])))

def b4g11 (i : ℕ) : List (List ℕ) :=
  (if i < 92 then (if i < 90 then (if i < 89 then [[31,12262,15850,w19],[w5,w37,w11,w20],[w8,w44,w7,w19]] else [[31,w54,w10,w38],[w0,w39,w11,w20],[w0,w34,w11,w20]]) else (if i < 91 then [[31,w8,w2,22323],[w0,w11,18453,w13]] else [])) else (if i < 94 then (if i < 93 then [[w11,w20,w10,w45]] else [[w7,w19,w12,w38]]) else (if i < 95 then [[31,1830,w2,22335],[511,w0,w56,w16]] else [])))

def b4g12 (i : ℕ) : List (List ℕ) :=
  (if i < 100 then (if i < 98 then [] else (if i < 99 then [[w0,w58,w39,w7]] else [[w0,w39,w7,w27],[w0,10510,w34,w11]])) else (if i < 102 then (if i < 101 then [] else [[12262,15850,w4,w22]]) else (if i < 103 then [] else [351::28146::t0,[w1,w9,w16,32359],[w0,w34,w11,w27]])))

def b4g13 (i : ℕ) : List (List ℕ) :=
  (if i < 108 then (if i < 106 then (if i < 105 then [[31,w0,5418,w43]] else []) else (if i < 107 then [[31,w0,w58,w23]] else [502::27935::t0])) else (if i < 110 then (if i < 109 then [[w1,4276,w2,31152],[502,4256,w2,31152],[511,608,w9,w17],[w0,w39,w7,w31]] else []) else (if i < 111 then [[31,w29,w49,w7]] else [])))

def b4g14 (i : ℕ) : List (List ℕ) :=
  (if i < 116 then (if i < 114 then [] else (if i < 115 then [[31,w0,10434,15850],[31,w60,w3,w38],511::w47::t12] else [])) else (if i < 118 then (if i < 117 then [[w0,w33,w7,w19],[w0,w39,w7,15871],[w33,w11,w7,w26]] else []) else (if i < 119 then [[w1,w5,18979,w3],511::w47::t0,[3487,w4,w10,w6],[w0,w59,w7,w19],[w5,w37,w31,w4]] else [476::w8::t14])))

def b4g15 (i : ℕ) : List (List ℕ) :=
  (if i < 124 then (if i < 122 then (if i < 121 then [[w0,w33,w11,w20],[w5,w48,w37,w2]] else []) else (if i < 123 then [[31,w8,18979,w3],[31,12262,15871,w4],[w0,w59,w11,w20],[w8,w44,w31,w4]] else [[w0,w39,w37,15850]])) else (if i < 126 then (if i < 125 then [[w0,w44,w2,w62]] else [[w39,11999,w7,w4],[11871,15519,w4,w14]]) else (if i < 127 then [[31,w9,w17,32359],[511,w32,w16,w17],[3578,w4,w12,w6],[w0,w59,15850,w19],[w5,w37,15871,w4],[w5,w2,22515,w14]] else [])))

def b4g16 (i : ℕ) : List (List ℕ) :=
  (if i < 132 then (if i < 130 then (if i < 129 then [[w0,w39,w7,27103]] else []) else (if i < 131 then [[31,408,517,w9],[31,w1,w50,w35],[w0,w59,15519,w20]] else [[w39,w7,w4,w9]])) else (if i < 134 then (if i < 133 then [[31,w1,w49,27955],[31,1506,w49,w35],[w1,1055,w49,w35]] else []) else (if i < 135 then [[w5,w40,w34,w2]] else [[3462,w5,w7,w12]])))

def b4g17 (i : ℕ) : List (List ℕ) :=
  (if i < 140 then (if i < 138 then (if i < 137 then [[3462,w5,w7,w3],[w0,w43,w23,w22],[w5,w2,w62,w12]] else [[31,w49,w7,w38],[w5,w2,w62,w3],[w8,w19,w23,w12]]) else (if i < 139 then [476::w5::t9,511::3162::t12] else [[w0,w44,w34,15519]])) else (if i < 142 then [] else (if i < 143 then [511::3162::t0] else [])))

def b4g18 (i : ℕ) : List (List ℕ) :=
  (if i < 148 then (if i < 146 then (if i < 145 then [[w5,w20,w41,w10]] else []) else (if i < 147 then [[w0,w7,w4,22304]] else [[w0,w34,w11,27134]])) else (if i < 150 then (if i < 149 then [] else [[31,w8,17189,w3],[w0,w11,w3,29189]]) else (if i < 151 then [[w0,w11,w4,w62],[w18,w25,w6,w30]] else [[31,w8,17189,w10],3162::w8::t25])))

def b4g19 (i : ℕ) : List (List ℕ) :=
  (if i < 156 then (if i < 154 then (if i < 153 then [[31,w29,w7,w35]] else [[31,15850,w4,20505],[3162,w8,w11,w10]]) else (if i < 155 then [[511,w4,w3,27994],[w5,w48,w7,w4]] else [31::11990::t24,[w1,w5,17009,w12]])) else (if i < 158 then (if i < 157 then [[w1,w5,17009,w3],[w0,w36,w41,w14],[w0,w7,20324,w13],[w0,w7,w3,29280]] else [[31,11990,w23,w10],[511,w47,w28,w4],w5::w39::t19,w5::w34::t19]) else []))

def b4g20 (i : ℕ) : List (List ℕ) :=
  (if i < 164 then (if i < 162 then (if i < 161 then [[w0,w39,w7,w13],[w0,w11,w57,w13]] else [[w0,w39,15583,w20],[w0,w34,15854,w19]]) else (if i < 163 then [[31,w1,w47,w49],[w0,w34,w19,w16],[w0,w20,w41,w13]] else [])) else (if i < 166 then (if i < 165 then [[w0,w34,w11,w13],[w44,w34,11852,w2],[w9,w16,w17,w30]] else []) else (if i < 167 then [[w0,w19,w23,w13],[w11,w23,w13,w26]] else [[351,28048,w25,w6],[w5,10510,w34,w2]])))

def b4g21 (i : ℕ) : List (List ℕ) :=
  (if i < 172 then (if i < 170 then (if i < 169 then [] else [[340,w1,27935,w6]]) else (if i < 171 then [[31,408,28146,w9]] else [[w5,w34,w2,w27],[w8,w39,w4,w6]])) else (if i < 174 then (if i < 173 then [] else [[w0,w39,w20,w17]]) else (if i < 175 then [[511,w5,w49,w7]] else [[w1,w0,w11,22257],[502,27928,w18,w6],w47::w4::t18])))

def b4g22 (i : ℕ) : List (List ℕ) :=
  (if i < 180 then (if i < 178 then (if i < 177 then [] else [w0::w39::t24]) else (if i < 179 then [] else [[31,w7,w35,w38],[511,w0,17189,w3],[511,w4,w3,31669],[w0,w39,w23,w10],[w5,w34,w4,w6]])) else (if i < 182 then (if i < 181 then [[31,w0,w7,22317]] else [[31,w8,w49,w23]]) else (if i < 183 then [] else [[511,w4,w3,31609]])))

def b4g23 (i : ℕ) : List (List ℕ) :=
  (if i < 188 then (if i < 186 then (if i < 185 then [[31,340,28146,w6]] else []) else []) else (if i < 190 then (if i < 189 then [[w0,w39,w34,w2],w5::w33::t19] else []) else (if i < 191 then [[31,12287,15850,w4],[511,w0,17009,w3],w5::w59::t19,[w29,w44,w7,w4]] else [[w0,w39,w7,22304]])))

def b4g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then (if i < 194 then (if i < 193 then [[31,1830,w43,w2],[511,w5,w48,w7],[w0,w36,w11,w62],[w0,w39,w7,w12]] else []) else (if i < 195 then [] else [[w0,w34,w11,w62]])) else (if i < 198 then [] else (if i < 199 then [[31,w29,w54,w9],[2126,w5,w34,w2],[w0,w34,w11,22515]] else [[w0,w34,w11,w10]])))

def b4g25 (i : ℕ) : List (List ℕ) :=
  (if i < 204 then (if i < 202 then (if i < 201 then [[w0,w7,22304]] else [[w37,w11,w4,w45]]) else []) else (if i < 206 then (if i < 205 then [[31,w1,w47,w35],[w0,w11,w62]] else []) else (if i < 207 then [[w0,w39,w7,22335]] else [[w1,w0,w11,w62]])))

def b4g26 (i : ℕ) : List (List ℕ) :=
  (if i < 212 then (if i < 210 then (if i < 209 then [[204,w5,w46,w7],[511,w47,w46,w4],[w5,w48,w7]] else []) else (if i < 211 then [[w0,8394,w39,w7]] else [[31,3578,w24,w3]])) else (if i < 214 then [] else (if i < 215 then [[31,w0,w23,22335],[w37,12287,w11,w4]] else [[31,w0,w7,22304],[w5,w34,w2,27134]])))

def b4g27 (i : ℕ) : List (List ℕ) :=
  (if i < 220 then (if i < 218 then (if i < 217 then [[511,w5,w7,w35]] else []) else (if i < 219 then [[w5,w2,w4,w62]] else [])) else (if i < 222 then (if i < 221 then [] else [[w5,w39,w7,w4],[w5,w34,w7,w4]]) else (if i < 223 then [[w0,w3,29189,w16],[w44,12287,w7,w4],w59::11871::t19] else [[31,w8,w23,w35]])))

def b4g28 (i : ℕ) : List (List ℕ) :=
  (if i < 228 then (if i < 226 then (if i < 225 then [3162::w8::t14,3462::w5::t9] else [[31,12270,15854,w4]]) else (if i < 227 then [[31,340,4105,w6],31::4060::t24] else [[31,w1,4773,w4],[204,511,w47,w3]])) else (if i < 230 then [] else (if i < 231 then [[w0,w39,w37,w15]] else [[31,w1,4713,w4],[w44,w34,11871,w2]])))

def b4g29 (i : ℕ) : List (List ℕ) :=
  (if i < 236 then (if i < 234 then (if i < 233 then [w5::w34::t5] else []) else (if i < 235 then [] else [[w5,w7,w4,27100]])) else (if i < 238 then (if i < 237 then [[w0,w39,w7,w24]] else [[w8,w7,16672,w12]]) else (if i < 239 then [] else [[31,12262,15850,w24],511::27994::t0,[w5,w37,w11,w24],[w8,w44,w7,w24]])))

def b4g30 (i : ℕ) : List (List ℕ) :=
  (if i < 244 then (if i < 242 then (if i < 241 then [[31,w43,11746,w4],[31,w37,11456,w4],[31,w37,11972,15560],[1024,w39,w37,w4],[1055,w43,w37,w4],[w0,w34,w11,w24],[w8,w15,w13,w45]] else []) else (if i < 243 then [[31,w1,11338,w4],[31,w47,w37,w4],[w1,w47,w44,w4],[w0,w44,w34,w15],[w7,w4,w13,w45]] else [[w1,w5,w2,22257]])) else (if i < 246 then (if i < 245 then [[w0,w3,29280,w17]] else [[31,12262,w4,16917]]) else (if i < 247 then [] else [[w0,w39,w7,w23]])))

def b4g31 (i : ℕ) : List (List ℕ) :=
  (if i < 252 then (if i < 250 then [] else (if i < 251 then [[31,204,w1,28159],[31,204,1506,w13],[31,w1,1228,w13],[31,3146,w37,w4],[204,w1,1055,w13],[w5,w8,w33,w15]] else [[511,w47,w24,w3]])) else (if i < 254 then (if i < 253 then [[1024,w44,w34,w4],[w0,w48,w39,w7],[w0,w34,w2,22496],[w5,w33,w7,w4],[w5,w11,w53,w10]] else [[w5,w37,w4,w41]]) else (if i < 255 then [[31,3456,w0,w56],[517,3487,w0,w3],[w5,w59,w7,w4]] else [])))

def b4 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then b4g0 i else b4g1 i) else (if (i / 8) < 3 then b4g2 i else b4g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then b4g4 i else b4g5 i) else (if (i / 8) < 7 then b4g6 i else b4g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then b4g8 i else b4g9 i) else (if (i / 8) < 11 then b4g10 i else b4g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then b4g12 i else b4g13 i) else (if (i / 8) < 15 then b4g14 i else b4g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then b4g16 i else b4g17 i) else (if (i / 8) < 19 then b4g18 i else b4g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then b4g20 i else b4g21 i) else (if (i / 8) < 23 then b4g22 i else b4g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b4g24 i else b4g25 i) else (if (i / 8) < 27 then b4g26 i else b4g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then b4g28 i else b4g29 i) else (if (i / 8) < 31 then b4g30 i else b4g31 i)))))

def b5g0 (i : ℕ) : List (List ℕ) :=
  (if i < 4 then (if i < 2 then (if i < 1 then [[31,w1,w29,w48,w2],[31,517,w8,w4,w10],31::w0::w33::t19,[31,w0,w7,18802,w25],[31,w8,w21,7775,w2],[31,w8,w42,7757,w2],[31,w8,w4,18975,w3],[w1,w5,w11,16883,w3],[w0,w5,w33,w2,w7]] else [[31,340,w9,w25,w6],[31,w47,w7,w4,w10],31::w8::w19::t9,[340,w1,w15,w3,w18],[511,w8,w15,w3,w45]]) else (if i < 3 then [31::340::4105::t2,[31,w1,615,w32,4587],[31,w0,w33,6114,w15],[31,w0,5644,w2,22045],[31,w0,w43,w4,w23],31::w0::w59::t19,[31,w4,w10,w38,w6],[w1,w0,w33,w42,w15],511::w0::w44::t19,999::w0::w2::t31,[w0,6114,w2,w11,w13]] else [31::w1::18975::t0,31::w8::w19::t22,31::4847::t34,[511,w7,w4,w3,w45]])) else (if i < 6 then (if i < 5 then [30::w1::3136::t10,[31,511,w0,w48,w7],[31,615,999,w7,w9],31::w0::w58::t19,[31,w7,w24,w3,w38],[w1,639,w2,w12,w26],511::w47::t41,[w5,w8,w33,w2],[w5,w8,w2,w13,w18]] else [[31,w8,w46,w4,w23],[31,w43,w2,w20,w25],w5::w8::w11::t9,[w5,w44,w2,w4,w14]]) else (if i < 7 then [[31,w1,3687,w9,w16],31::w1::11990::t9,31::w1::w54::t21,31::w1::28159::t0,[31,w0,w21,w11,w23],[31,w7,w4,w57,w10],[31,w4,w23,w10,w9],[511,w0,w2,w12,w56]] else [[31,408,w1,615,w9],[31,w1,615,w9,w38],[31,w1,w0,w52,w56],[31,999,w0,w2,w56],[31,999,w0,w52,w3],w1::511::27935::t0,[w0,w29,w28,w11,w7],[w5,w8,w28,w2,w31],w5::w8::w11::t22,[w8,w7,w3,w27,w22]])))

def b5g1 (i : ℕ) : List (List ℕ) :=
  (if i < 12 then (if i < 10 then (if i < 9 then [31::w1::11990::t22,31::w1::w54::t29,[31,w0,w43,w2,22045],[w1,615,w4,w9,w22],[511,w18,w25,w6],w5::w34::t13] else [[31,w1,w24,w18,w6],[31,999,w0,w52,w10],[31,w34,12270,w2,w4],w0::w2::w53::t31,w5::w34::t2]) else (if i < 11 then [[31,w8,w4,w25,w17],[w1,w5,w36,w2,22515],3578::w0::w11::t1,[w0,w36,w34,w11,w4]] else [31::w1::w53::t0,31::w1::16672::t0,476::w1::w5::t1,w1::w5::w36::t10,[511,w9,w18,w25,w6]])) else (if i < 14 then (if i < 13 then [[31,w0,w33,w2,w38],[31,w0,5644,w7,w4],[31,w8,w7,w61,w3],[204,w1,w0,w46,w11],[w1,w0,w48,w11],[w0,w42,6114,w2]] else [[31,w51,w8,w21,w2],[31,w51,w8,w54,w3],[31,w0,w21,w4,w23],[31,w8,w2,w3,30637]]) else (if i < 15 then [31::w1::16883::t0,31::511::w60::t21,31::w8::w54::t4,[31,w4,w18,w16,w14],[511,w0,w5,w54,w3],[3456,w0,w3,w17,w22],[w8,w11,w7,w3,w18],[w8,w4,w3,w17,w22]] else [31::476::w8::t1,[31,w1,615,4060,w3],[31,w51,w8,w54,w10],31::w0::w42::t19,[31,w8,w2,w10,30637],[31,w34,w2,w4,w9],[w0,w8,w11,w20,w13]])))

def b5g2 (i : ℕ) : List (List ℕ) :=
  (if i < 20 then (if i < 18 then (if i < 17 then [[31,w1,w29,w32,w6],[31,w1,w24,w25,w6],31::w8::w39::t2,[w1,511,w4,w18,w6],[w8,w4,w10,w17,w22]] else [[31,w1,3687,w9,w17],31::w1::27994::t0,[204,511,w5,w7,w3],[w1,w5,w24,w12,w6],[511,w5,w15,w3,w38],[w0,w43,w7,w3,w22]]) else (if i < 19 then [[31,w1,615,w31,w9],[31,w0,w3,29311,w17],31::w8::w39::t10,[w0,w39,w7,w4],w0::w2::16672::t16,w8::w7::w19::t11] else [[w1,615,639,w11,w9],[511,w47,w0,w2,27994],3487::w0::w8::t9,[w0,w5,w7,w19,w13],w0::8458::w11::t26,w0::w43::w7::t31])) else (if i < 22 then (if i < 21 then [[31,204,w0,w46,w7],31::340::w15::t21,[31,w1,615,w32,w18],[31,615,w9,w18,w14],[31,w0,w48,w7],[w1,511,w0,w11,w35],511::w0::w20::t14,[w0,w44,w2,w24,w14],[w5,w8,w2,w41,w10]] else [[31,w1,615,w32,4287],[31,w1,w36,w9,w16],[31,12262,15850,w4],511::517::w0::t25,[w5,w8,w2,w23,w12],[w5,w37,w11,w4],[w8,w44,w7,w4]]) else (if i < 23 then [[31,w1,11852,w18,w16],31::511::28146::t0,[511,w9,w16,w17],w0::8338::w7::t26,[w0,w34,w11,w4],[w5,w4,w12,w16,w14]] else [[31,w5,w8,w58,w2],[w1,w5,w4,w13,w6],[w0,w11,w7,w41,w13],[w5,w4,w3,w16,w14]])))

def b5g3 (i : ℕ) : List (List ℕ) :=
  (if i < 28 then (if i < 26 then (if i < 25 then [[31,w1,w29,w2,w35],31::w1::28160::t0,31::999::w9::t27,[31,w0,w21,w7,13983],[31,w0,w42,w7,w52],[31,w8,w24,w10,w6],[w1,639,w9,w6,w16],w1::w5::w31::t12] else [[31,w1,615,w32,w11],[31,615,w11,w9,w14],31::w7::w19::t21,[w1,w0,w39,w11,w4],w50::3578::w0::t25]) else (if i < 27 then [31::w1::w61::t0,[31,w1,w9,28672,w6],[31,w0,w53,w10,29849],[31,w2,w53,w57,w10],[31,w4,w23,w3,w38],[w1,w5,w48,w2,w4],[511,w0,w33,w11,w7]] else [[31,w1,615,w32,w25],[31,w1,w0,w41,w35],[31,w1,w57,w3,29849],[31,w0,w42,6114,w2],[31,w0,w42,w2,w38],[31,w0,w34,w2,27134],[31,w0,16883,w3,29849],[31,w8,w4,w13,w6],[31,w2,16883,w57,w3],31::w7::w19::t29,3578::w0::w5::t14,[w0,w11,w7,w23,w13]])) else (if i < 30 then (if i < 29 then [[31,511,w0,w7,w35],31::w8::w31::t12,[511,w8,w4,w12,w6],[w0,w11,w7,w3,32528]] else [[31,w1,w47,w24,w3],[31,w0,w2,w3,29189],w5::w11::w7::t21]) else (if i < 31 then [[31,w0,w2,w4,w62],[31,w8,w48,w2,w4],[511,w15,w3,w18,w25],[w0,w37,w59,w2,w19]] else [[31,w1,w0,w23,w35],[31,w1,w32,w19,w6],[31,w1,w4,w3,29671],31::3162::w8::t2,31::w19::t34,[511,w0,w11,w53,w3],511::w0::w19::t9,[511,w11,w3,w26,w17],w5::w11::w7::t29,[w5,w11,w3,w14,w27]])))

def b5g4 (i : ℕ) : List (List ℕ) :=
  (if i < 36 then (if i < 34 then (if i < 33 then [[31,w1,615,w32,w4],[31,615,w4,w9,w14],[31,w5,w37,w7,w4],[31,w8,w37,15850,w4],w1::3162::w0::t14,w1::w0::w39::t5,[w1,w5,w44,w7,w4],w5::w2::w24::t16] else [31::3162::w8::t10,[31,w0,w39,w7,w4],[31,w0,w34,w7,w4],511::w47::t6,w5::w11::w20::t4]) else (if i < 35 then [[31,w8,w2,23231,w3],[31,w8,w15,w10,w45],639::w0::t53,[w0,w33,w42,6114,w2],[w0,w43,w2,w20,w22]] else [[31,511,w4,w25,w6],31::w9::w45::t8,w1::511::4060::t14,[w1,615,3687,w9,w22],[w1,w5,w15,w12,w38]])) else (if i < 38 then (if i < 37 then [[31,w1,11871,15519,w4],31::3462::t42,[31,w8,w44,w7,w4],[31,w7,w4,w10,w45]] else [[31,w0,w21,8338,w7],[31,w8,w28,w7,w19],[w1,w5,w28,w11,w20],[w1,w9,w6,w16,w30],[w0,6114,w2,w11,w10],[w44,11871,w2,w4,w14]]) else (if i < 39 then [[31,w1,w9,31744,w6],[31,w0,w43,w2,w53],[31,w8,w2,22335],[w1,w0,w11,w3,32359],[w50,w0,w3,w16,w14],[w0,w8,w2,w41,w13]] else [2::511::w55::t0,[20,w1,w55,w18,w6],[340,w1,w2,w18,w6],[w1,w0,w11,w4,27100],[511,w5,w4,w10,w6]])))

def b5g5 (i : ℕ) : List (List ℕ) :=
  (if i < 44 then (if i < 42 then (if i < 41 then [[2,511,w0,9352,w13],[31,w1,511,w4,28159],[31,w1,1535,w4,w13],[31,w1,w5,w54,w9],[31,w1,3788,w31,w13],[31,w1,w29,13516,w13],[31,511,1506,w4,w13],[31,w0,w2,w57,w13],[31,w5,w37,15850,w4],[w1,511,1055,w4,w13],[w1,w0,w12,w6,32392]] else [[31,w1,w9,28703,w6],[31,w7,w4,w12,w38],[511,w5,w7,w24,w3],[w5,w8,w28,w11,w7]]) else (if i < 43 then [[31,999,w0,w21,w2],[w1,w5,w36,w4,w16],[w0,w33,w11,w7],w0::w44::w59::t19,[w0,w11,w7,w13,w18]] else [31::w1::18979::t3,[31,w0,w43,w20,w6],[w1,w0,w36,w19,w6],[511,w51,w0,w54,w3],[511,w0,w2,w3,30637]])) else (if i < 46 then (if i < 45 then [[31,w0,8338,w31,w6],31::w0::w34::t5,[w1,511,615,w5,w9],[w1,w5,w44,15519,w4],511::w0::w54::t4,[511,w5,w8,w15,w13],[w0,w29,w3,w16,w17],w0::w36::w11::t16,w4::w9::t52] else [[31,w0,w2,w19,22045],[31,w0,w2,w20,22045],[31,w8,w43,w4,w17],[w0,w21,w2,w20,w22],w0::w36::w11::t15]) else (if i < 47 then [[31,w1,w20,w9,w16],[31,w0,w21,w7,16077],[31,w0,7757,w7,w52],[31,w0,w7,w3,32359],[31,w2,w23,w13,w26],[w1,511,w5,w49,w2],[511,w5,w7,w4,w13],w0::w7::w19::t7,[w11,w7,w12,w13,w26],[w11,w4,w12,w18,w14]] else [[31,w0,w37,w7,w24],[31,w0,w7,w4,27100],w0::w7::w19::t17,[w11,w7,w3,w13,w26],[w11,w4,w3,w18,w14]])))

def b5g6 (i : ℕ) : List (List ℕ) :=
  (if i < 52 then (if i < 50 then (if i < 49 then [[31,w1,w29,15564,w13],[31,w1,11980,w13,w16],[31,w1,w9,w6,32392],[31,511,615,w8,w9],31::w8::w24::t24,[31,w21,w7,w52,w26],511::2143::w8::t5,511::2534::w5::t5,[w0,w43,w39,w7]] else [[31,w1,w47,w4,27994],[31,w0,w21,w2,w53],[w1,w0,w11,w53,w12],[w0,w11,w7,w13,w25],w0::w7::w19::t23]) else (if i < 51 then [[31,511,w8,w49,w2],[31,w5,w15,w10,w38],[31,w8,w42,7775,w2],w47::w0::w29::t13,[w0,w5,w2,w23,w13],w0::w11::w20::t7,[w8,w28,w7,w4,w22]] else [[31,w0,w37,w11,w24],31::w8::7757::t5,31::w8::w58::t2,[w1,w0,w44,w11,w24],w0::w11::w20::t17])) else (if i < 54 then (if i < 53 then [[31,w1,w0,w2,22317],[31,w43,w7,w10,w9],[w1,w0,w11,16883,w12],[w1,w5,w36,w2,w24],w8::w31::w4::t11] else [[31,35,w1,1024,w35],31::w8::w58::t10,w0::w11::w20::t23]) else (if i < 55 then [2::511::3140::t5,31::204::w1::t0,[31,w1,517,w4,w9],[31,w1,w33,w15,w26],[31,3456,w8,w4,w10],[w0,w21,w7,w52,w22]] else [[31,w1,w0,w2,22257],[31,w0,w37,15850,w24],[31,w0,w10,w6,32392],[31,w8,w21,w2,w24],[w0,8458,w11,w7,w13]])))

def b5g7 (i : ℕ) : List (List ℕ) :=
  (if i < 60 then (if i < 58 then (if i < 57 then [[31,w1,3480,w29,w9],[31,w0,w43,w37,15560],[31,w0,w43,w23],[31,w8,w21,w4,w17],31::w32::w18::t8,[31,w37,12262,w7,w4],[w1,615,w0,w32,w22],[w1,w0,w33,w11,w4],511::w7::w19::t3,615::w0::w9::t20] else [[31,w1,999,w4,w9],[31,w1,w19,w9,w17],[31,999,w0,w11,w10],w5::w8::w21::t5]) else (if i < 59 then [[31,340,w2,w25,w6],31::511::4060::t9,[31,w43,w37,w2,w26],[w1,w0,w5,w33,w15],[w1,w0,w59,w11,w4],[511,w0,w37,w11,w4],w0::w49::w2::t20,[w0,w36,w2,w19,w14],[w0,w2,w4,22045,w22],[w0,w2,w4,22496,w14]] else [[31,w1,615,3687,w32],[31,615,3687,w9,w14],[31,w0,w21,w43,w7],31::w31::w4::t21,[w1,w5,w7,w24,w12],615::w9::t52])) else (if i < 62 then (if i < 61 then [[31,w0,w7,16672,w10],[31,w37,12262,w11,w4],[31,w9,w6,w17,w30],511::w11::w20::t3,[w0,w40,w2,w19,w14],w0::w39::w7::t4,w5::w8::w40::t5,[w5,w8,w15,w13],[w5,w40,7908,w2,w14]] else [[31,35,w1,3072,w35],[31,w0,w58,w11,w7],[31,w0,w37,w4,16917],[31,w0,11990,w7,w3],[w1,639,w0,w7,w12],511::3162::t32,w0::w34::w11::t11]) else (if i < 63 then [[31,w0,w8,w33,w15],[31,w0,8338,w7,w16],[31,w0,w7,w13,32392],[31,w29,w37,w2,w4],w47::w8::t48,[w5,w8,w3,w6,w30],[w5,w7,w4,w13]] else [[31,w0,w43,w39,w7],[31,w0,11990,w7,w10],[31,w8,w7,w24,w12],[340,w1,w5,w60,w3],w1::3480::w0::t14,[w1,w5,w4,w12,30120],511::w5::w4::t24,w51::w0::w2::t18,w5::w31::t49])))

def b5g8 (i : ℕ) : List (List ℕ) :=
  (if i < 68 then (if i < 66 then (if i < 65 then [31::511::4105::t0,[31,999,w0,w4,w10],[31,w0,w33,w7,w4],[31,w0,w11,w53,w10],[31,w37,12262,15850,w4],[w1,511,w5,w48,w2],w1::w0::w39::t13,[w0,w40,w2,w45,w14],[w0,w36,w34,w11],[w0,w43,w37,w2,w22],[w0,w2,w19,w20,w13]] else [[31,w1,608,w4,w9],[31,w0,w37,w4,w41]]) else (if i < 67 then [[31,w1,1024,w48,w12],[31,w1,2116,9352,w12],[31,w1,3140,8328,w12],31::w1::3487::t12,[31,w0,w59,w7,w4],[w1,w5,w11,w24,w10],[511,w0,w44,w7,w4],1158::w5::t48] else [[31,340,w8,w60,w3],[31,w1,w4,27994],[31,w43,w2,w20,w9],[w1,w0,w36,w34,w11],[w1,w5,w28,w31,w4],[511,w0,w28,w7,w19],[511,w28,w11,w7,w26]])) else (if i < 70 then (if i < 69 then [[31,511,w8,w48,w2],[31,w0,6114,w15,w13],[31,w0,w58,w7,w4],[31,w0,w15,w13,w38],31::w32::w4::t8,[w1,w0,w42,w15,w13],[511,w0,w7,w41,w13]] else [[31,w1,w42,w15,w26],[31,w0,w37,w4,w23],[31,w43,w7,w4,w25],[w1,w0,w44,w4,w23]]) else (if i < 71 then [[31,w1,511,615,w32],31::w1::3487::t0,[31,w1,w54,w10,w9],31::511::w23::t0,[31,w8,w11,w24,w10],[31,w8,w4,w10,29849],[w1,w50,w5,w4,w12]] else [31::476::w1::t0,[31,w1,615,w32,4847],[31,w1,w9,29849,w6],[31,w8,w28,w31,w4],[511,w0,w28,w11,w20]])))

def b5g9 (i : ℕ) : List (List ℕ) :=
  (if i < 76 then (if i < 74 then (if i < 73 then [31::w1::18964::t0,[31,w0,w36,w2,w62],[w1,639,w0,w4,w12],[511,w0,8351,w7,w13],[511,w0,8682,w11,w13],[w0,w39,w7]] else [[31,384,517,w0,w56],[31,w1,615,w0,w35],[31,w1,w0,5667,w2],[31,w1,w55,w9,32154],[31,w1,w55,28502,w6],31::w1::27922::t0,[31,w0,w2,23049,w3]]) else (if i < 75 then [[31,w0,w42,w7,13983],[31,w0,w59,15850,w4],[31,w5,w7,w24,w10],[w0,w34,w2,w19,w12],[w5,w28,w11,w4,w14]] else [[31,w0,w34,w2,w62],[31,w0,w7,w52,w13],[31,w0,w7,w61,w10],3456::3487::t42,[w0,w39,w2,w20,w3],[w0,w34,w2,w19,w3]])) else (if i < 78 then (if i < 77 then [[31,w8,5644,w2,w4],[31,w8,7757,w15,w10],[511,w0,w11,w23,w13],[w0,w34,w11]] else [[31,w1,615,w0,w56],31::w1::3578::t12,[31,w1,w0,w21,w54],[31,w0,w8,w42,w15],35::w1::t45,[w0,w39,w2,w20,w10],[w0,w11,w7,w10,w18]]) else (if i < 79 then [[31,w0,w34,w2,22515],[31,w0,w10,29849,w6],[w5,w8,w3,w16,w17],[w5,w36,w34,w2,w4]] else [[31,w0,w42,w7,w4],31::w0::w34::t10])))

def b5g10 (i : ℕ) : List (List ℕ) :=
  (if i < 84 then (if i < 82 then (if i < 81 then [[31,w1,639,w4,w9],[31,615,w0,w32,w14],[31,w21,w7,w4,w25],[204,w1,w5,w46,w2],[w1,w5,w48,w2],w1::w29::w4::t14,[511,w0,w7,w9,w16]] else [31::w1::3578::t0,w1::517::t45,[w1,w5,w4,w23,w12],511::w0::w58::t2,[w0,w11,w7,w12,w25],w0::w7::w19::t26,[w11,w7,w12,w10,w26]]) else (if i < 83 then [[31,3578,w5,w2,w9],w1::w5::13470::t29,[w5,w8,w2,w13,w16]] else [[31,w1,w32,w4,w16],[31,w1,w56,w26,w6],31::615::w32::t8,[31,w4,w9,w16,w14],3487::w0::t39,3578::w0::t44,[w5,w8,w2,w20,w13]])) else (if i < 86 then (if i < 85 then [[31,204,w8,w46,w2],[31,w1,615,4071,w9],[31,w1,999,3687,w9],[31,511,w8,w32,w6],[31,w0,w2,w62],[31,w8,w48,w2],[31,w8,w4,w41,w10],[w1,w0,w33,7775,w2],[w1,w0,w11,16659,w12],[w1,w0,w11,w24,w13],[w1,w5,w33,7748,w2],w47::w5::w8::t13,[w0,w7,w41,w13],[w0,w7,w3,w16,w30]] else [31::w1::4060::t0,[31,w0,w43,w7,w19],[31,w8,w4,w23,w12],[w1,w0,w36,w7,w19],[w1,w0,w35,w6,w22],[511,w0,w23,w41,w3],w0::w11::w20::t26,w0::w7::w19::t18,[w5,w2,w3,w25,w30],[w11,w7,w3,w26,w30]]) else (if i < 87 then [31::3456::w0::t24,31::3480::t42,31::3578::w5::t6,[31,w33,6114,w2,w26]] else [[31,w1,w0,w2,w62],[31,w1,w0,w2,22304],[31,w51,w2,w3,w38],[31,w0,w39,w7]])))

def b5g11 (i : ℕ) : List (List ℕ) :=
  (if i < 92 then (if i < 90 then (if i < 89 then [[31,w1,3687,w35,w6],31::517::999::t0,[31,w0,w33,8166,w2],[31,w8,w33,7748,w2],[31,w8,w46,w7,w19],[w1,511,w5,w2,w35],[w1,w5,w46,w11,w20]] else [[31,w1,w36,w18,w6],[31,w51,w2,w10,w38],[31,w0,w43,w11,w20],[31,w7,w19,w10,w9],[w1,615,w9,w27,w22],[w1,w0,w36,w11,w20],[w1,w0,w56,w6,w22],[511,w9,w25,w6,w16],w0::w11::w20::t18,w5::w8::w21::t13]) else (if i < 91 then [[31,w1,4060,w31,w3],[31,w1,w29,w60,w3],31::w2::w60::t21,[w0,w5,w33,6114,w2],[w0,8458,w11,w7,w10],[w5,w34,w2,w4]] else [31::w1::3162::t6,[31,w1,3480,4060,w3],[31,w0,w8,w56,w6],[w47,w0,w2,w31,w10]])) else (if i < 94 then (if i < 93 then [[31,511,w8,w2,w35],[31,615,999,w9,w17],[31,w0,w7,w24,w13],[31,w8,w43,w10,w6],[w1,615,639,w9,w16],w0::w32::t52,[w0,w33,6114,w2,w22],[w0,w11,w23,w13],w5::w8::w33::t5,[w5,w29,w7,w4,w12]] else [[31,w1,3162,w4,w10],[w1,w5,w39,w2,w4],511::w9::w18::t27,[w5,w8,w2,w13,w17],[w5,w11,w7,w10,w9]]) else (if i < 95 then [[31,w1,w4,23231,w3],[31,w0,w52,w23,w10],[31,w37,12287,w2,w4],511::517::w0::t14,[w0,w8,w33,w42,w2],[w0,8338,w11,w7,w12]] else [[31,w0,w7,22335,w3],[511,w0,w11,w9,w17],[w0,w8,w40,w11,w7],[w0,w21,w11,w7,w13],w5::w8::w40::t10,[w5,w8,w2,w13,w38]])))

def b5g12 (i : ℕ) : List (List ℕ) :=
  (if i < 100 then (if i < 98 then (if i < 97 then [[31,999,w0,w56,w6],[31,w0,w21,w7,w19],[31,w5,w4,w23,w10],31::w29::w7::t12,[31,w21,w11,w7,w26],511::w8::w19::t1] else [31::w50::w4::t15,[31,w0,w7,22335,w10],[31,w8,w39,w2,w4],[w1,w5,w36,w12,w6],[w5,w8,w28,w2,w30],[w8,w11,w7,w3,w45]]) else (if i < 99 then [[31,w1,615,w32,w16],[31,615,w9,w16,w14],[31,w2,w3,w25,32427],511::w11::w9::t27,w50::3578::w0::t14,[w0,w40,w11,w7,w13],[w0,w43,w7,w4,w22],[w0,w37,w59,w11,w4]] else [[31,w0,w43,w7,w27],[w1,w21,w15,w26,w22],[511,w5,w2,w53,w3],[w0,w11,w3,w17,w30],[w8,w7,w4,w19,w12]])) else (if i < 102 then (if i < 101 then [[31,w1,15500,w18,w16],[31,w0,w21,w11,w20],[31,w5,w8,w2,27994],[w1,w0,w42,w15,w12],[w1,w0,w48,w11,w13],[511,w8,w3,w45,w6],[w0,w5,w21,w11,w7],w0::w42::6114::t5,[w0,w36,w44,w2,w14],w0::w2::w35::t20] else [31::35::t34,[31,3456,w0,w7,w12],[w0,w37,w2,w20,w22],[w8,w46,w7,w4,w22]]) else (if i < 103 then [[31,w1,615,9236,w9],[31,w1,w0,w3,29287],[3487,w0,w7,w3]] else [[31,w0,6114,w15,w10],31::w29::w4::t9,[w1,w0,w36,w11,w27],[w1,w0,w23,w41,w12],[w5,w11,w7,w20,w10]])))

def b5g13 (i : ℕ) : List (List ℕ) :=
  (if i < 108 then (if i < 106 then (if i < 105 then [[31,w8,10256,w7,w19],[31,w8,w7,w3,w35],[w1,511,w5,13516,w13],[w1,w5,w11,w3,w35],511::w5::w20::t1,[511,w3,w26,w16,w17]] else [[31,w1,517,w32,w6],[31,w1,w15,w9,31001],[31,w0,w37,w2,w53],[31,w0,w37,w2,16672],[w1,w0,w44,w2,w53],[w1,w0,w44,w2,16672]]) else (if i < 107 then [[31,w1,615,27935,w9],[31,w1,w0,w49,w31],[w0,w29,w11,w7,w13],[w0,w44,w59,w7,w4],[w5,w8,w2,w31,w13]] else [20::w1::27935::t0,[24,w1,27924,w9,w16],[31,w1,615,3711,w9],[31,w1,639,3687,w9],[w1,w5,w2,w4,27100],[w0,w8,w21,w15,w22],w0::w39::w37::t10])) else (if i < 110 then (if i < 109 then [[20,w1,4256,w2,31152],[31,w1,615,w9,w30],[31,511,w8,13516,w13],[31,w0,w43,w7,w31],[31,w0,w48,w7,w13],[31,w0,w37,w2,16883],w1::3103::w4::t28,w1::w5::15500::t28,2534::w5::w2::t28] else [[31,w1,615,28146,w9],[31,w0,w34,15854,w4],[31,w0,w7,w4,22045],31::w0::w35::t8,[31,w7,w19,w3,w38],[w0,w21,w7,w4,w22]]) else (if i < 111 then [[31,w1,615,w18,w25],[31,w0,w34,w4,w16],[31,w0,w7,16690,w10],[31,w8,w21,w2,16077],[31,w8,7757,w2,w52],476::w1::w0::t25] else [[31,w0,w24,w23,w10],[31,w8,w2,w4,27100],[w1,w0,w3,w16,32359],[w0,w11,w7,w13,w9]])))

def b5g14 (i : ℕ) : List (List ℕ) :=
  (if i < 116 then (if i < 114 then (if i < 113 then [[31,w1,w3,29671,w27],[31,w0,w2,w20,22335],[w1,511,w5,15564,w13],3558::w5::w2::t28,w5::w36::t53] else [[31,w1,615,w32,w27],[31,615,w9,w14,w27],[31,w0,w49,w11,w14],[31,w0,w11,w4,22045],w5::w36::t47,[w5,w11,w7,w3,w38]]) else (if i < 115 then [[31,340,w2,w3,w38],[31,w1,w20,w18,w6],[31,w0,w4,w23,w13],[w5,w11,w4,w20,w10]] else [[31,w1,615,w4,w18],[w1,w0,w11,24309,w12],[w0,w29,w7,w41,w3],[w11,w4,w12,w9,w14]])) else (if i < 118 then (if i < 117 then [[31,w1,w0,w58,w54],[31,w1,w9,29671,w6],[31,511,w8,15564,w13],31::608::t34,[w1,w0,w11,24309,w3],511::608::t42,[511,w5,w3,w38,w6],[w0,w33,w42,w2,w14],w0::w44::w34::t13] else [[31,3487,w0,w7,w3],[31,w0,w7,24429,w3],[31,w0,15850,w4,22045],[w1,w5,w2,w53,w12],3578::w0::t25,[w5,w8,w2,w10,w16]]) else (if i < 119 then [[31,476,w0,w7,w3],[31,3456,w4,w10,w6],[31,w0,w23,w41,w10],[31,w0,w3,29189,w6],[w1,w5,w46,w31,w4],[w1,w5,w9,w6,w30],w1::27935::t45,[511,w0,w46,w7,w19],w5::w2::w20::t7] else [[31,w0,w7,24429,w10],[31,w5,w37,w2,w24],[31,w8,w4,w3,w56],[w1,w50,w0,w11,w10],[w1,w5,w44,w2,w24],511::w2::w19::t21,w5::w2::w20::t17])))

def b5g15 (i : ℕ) : List (List ℕ) :=
  (if i < 124 then (if i < 122 then (if i < 121 then [[31,w1,517,w9,w16],31::3162::w8::t1,[31,w0,w37,w2,w61],[31,w0,w34,w2,w24],[w1,w0,w44,w2,w61],[w0,w11,w7,w13,w16],w29::w7::w4::t11] else [[31,w1,w19,w25,w6],[w0,w11,w7,w19,w13],[w0,w11,w7,w20,w13],w5::w2::w20::t23]) else (if i < 123 then [[31,w1,615,w4,w25],31::w1::3480::t6,31::3554::w4::t22,[31,w0,w58,w7],[31,w8,w46,w31,w4],31::w8::15560::t22,[31,w8,w9,w6,w30],[w1,w5,w20,w12,w6],[511,w0,w46,w11,w20],2143::w8::t55,[3487,w0,w2,w10,w6]] else [[31,w1,999,w9,w16],31::w1::w60::t0,31::502::w55::t0,[31,w0,w43,w37,15850],[31,w8,w21,w43,w2],[31,w7,w3,w38,w27],[31,w31,w4,w10,w9],[w1,615,w5,w4,w12],[511,w0,10496,w11,w20],w0::w29::w11::t24])) else (if i < 126 then (if i < 125 then [[31,w1,w0,w48,w31],[31,w1,w0,w35,w16],31::w0::27504::t8,w1::w0::4060::t25,[w1,w0,w48,w39,w2],[w1,w5,w33,w2,w4],w5::w8::w33::t13,[w11,w7,w3,w9,w30]] else [[31,w1,615,13483,w9],[340,w1,w0,w18,w6],[w1,w0,w11,18453,w12],[w47,w0,w11,w7,w10],[w0,w44,w2,w19,w14],w5::w8::w33::t2,[w5,w8,w2,w12,w17],[w5,w46,w11,w4,w14],[w9,w6,w14,w27,w22]]) else (if i < 127 then [[31,w40,w15,w26,w14],31::w2::w57::t29,[w1,w50,w4,w12,w6],[w1,w5,w59,w2,w4],511::w47::t33,511::w47::w5::t6,[511,w5,w37,w2,w4],3167::w8::t55,[w0,w36,w11,w4,w14],[w5,w8,w7,w12,w6]] else [31::w8::11990::t10,[w0,w21,w11,w7,w12],w5::w8::w33::t10,w29::w11::t49])))

def b5g16 (i : ℕ) : List (List ℕ) :=
  (if i < 132 then (if i < 130 then (if i < 129 then [[31,w1,w0,w56,w16],[31,w1,w24,w18,w16],[31,w8,w33,w2,w4],[w1,w0,w11,18711,w13],[w0,w40,w11,w4,w14],[w0,w7,w4,w19,w13]] else [[31,w8,w19,w10,w6],w5::w34::t46]) else (if i < 131 then [[31,35,w1,w50,w3],[31,615,w8,w4,w10],[31,w8,w59,w2,w4],[31,w4,w3,w38,w17],[w1,w0,w44,w2,22515],[3578,w0,w2,w12,w6],[w0,w5,w40,w15,w14],[w0,w33,w11,w7,w13],[w11,w4,w3,w45,w14]] else [[31,340,w1,615,w9],[31,w1,639,w32,w6],[31,w1,w9,w6,32427],31::639::t34,[31,w43,w7,w4,w9]])) else (if i < 134 then (if i < 133 then [[31,w1,1024,w49,w35],[31,w0,4060,w7,w3],[31,w0,w7,18784,w10],[31,w5,w2,w53,w10],[31,w8,w58,w2,w4],[31,w4,w10,w38,w17],[w1,w0,w48,w11,w12],w0::w42::6114::t13,[w0,w11,w4,w20,w13],[w5,w36,w34,w2]] else [[31,w0,6114,w2,32528],[31,w2,w35,w9,w14],[w1,w0,w42,w2,32528],w1::w0::w48::t25,w0::w42::6114::t2,[w0,w40,w11,w7,w10],[w5,w8,w11,w10,w6],[w5,w7,w31,w4,w10]]) else (if i < 135 then [[31,w1,11990,w10,w6],[31,w0,w11,w7,28054],[31,w0,w3,w17,32359],[511,w0,10256,w7,w19]] else [[31,w1,w0,w35,w17],[31,w1,w3,29311,w27],[31,w0,w58,w7,w19],31::4038::w7::t28,31::4060::w7::t1,[w1,w5,w36,w34,w2],w0::w42::6114::t10,[w0,w28,w11,w7,w30]])))

def b5g17 (i : ℕ) : List (List ℕ) :=
  (if i < 140 then (if i < 138 then (if i < 137 then [[31,w0,w48,w34,w2],w1::w5::w24::t28] else [[31,w51,w8,w15,w3],w1::w5::w24::t14]) else (if i < 139 then [[31,408,517,w0,w3]] else [[31,w1,w9,29311,w6],[31,w51,w8,w15,w10],[31,w8,w2,w61,w10],[31,w29,w28,w7,w4],511::w5::w28::t19,w0::w39::w7::t6])) else (if i < 142 then (if i < 141 then [[31,w0,w48,w7,w12]] else [[31,w0,w48,w7,w3],340::w1::w5::t0,[w1,511,615,w9,w18],[w0,w39,w7,w4,w10]]) else (if i < 143 then [[31,w1,608,w9,w17],[31,w1,w32,27935,w6],31::3578::w4::t1,[31,w0,w37,w2,22335],[31,w21,w7,w4,w9],31::27935::t34,[w1,w5,w4,w13,w16],[511,w0,w11,w3,w56],[w0,w34,w11,w4,w12],[w8,w4,w10,w6,w22]] else [[31,w0,w48,w7,w10],[31,w8,w42,w2,w4],[31,w8,w49,w7,w4],[31,w37,12262,w2,w24],[31,w31,w4,w3,w38],[w1,w5,w49,w11,w4],w0::w34::w11::t6,[w0,w11,w7,w3,w63]])))

def b5g18 (i : ℕ) : List (List ℕ) :=
  (if i < 148 then (if i < 146 then (if i < 145 then [[31,340,w0,w25,w6],[31,w1,w32,w6,w30],[31,w0,w7,w24,27123],[31,w0,w7,16883,w35],[31,w43,w37,11972,w2],[w1,w47,w5,w4,w12],[w5,w34,w2],[w8,w7,w24,w3,w22]] else [31::340::w8::t0,[31,w0,w7,w54,w10],31::28146::t34]) else (if i < 147 then [[31,w1,615,w50,w9],[31,w1,615,w24,w9],[31,w8,w4,w13,w16],[w1,511,615,w11,w9],[w1,w0,w48,w2,w19]] else [[31,w0,w7,18802,w13],[31,w8,w7,w24,w35],[31,w8,w54,w3],[w1,w5,w11,w24,w35]])) else (if i < 150 then (if i < 149 then [[31,204,w0,w37,w2],31::w1::w47::t12,[31,w1,w0,w31,w35],[31,w0,w37,w2,27123],[204,w1,w0,w44,w2],[w1,w0,w11,w24,26943],[w1,w0,w11,w61,w35],511::w8::w4::t14] else [[31,w8,w54,w10],[31,w32,w6,w14,w27],[w5,w8,w7,w41,w3]]) else (if i < 151 then [[31,w0,w2,w53,w13],511::w47::t36,511::3162::t33,[511,w0,13450,w13,28671],[511,3654,w2,w13,28671]] else [[31,w1,3480,w5,w9],[31,w8,w39,w2],31::w4::w18::t8])))

def b5g19 (i : ℕ) : List (List ℕ) :=
  (if i < 156 then (if i < 154 then (if i < 153 then [31::w1::w47::t0,[31,w1,w29,28056,w9],[31,w1,4256,w4,w16],[31,w0,w37,w7,w19],31::w8::w24::t9,[31,6114,w2,w13,w26],[375,w1,w0,w11,w13],w1::511::w19::t0,[w1,w0,w44,w7,w19],[w1,w5,w2,16659,w12],[w1,w5,w2,w24,w13],[w0,w43,w7,w22]] else [[31,w1,615,w41,w9],31::w1::4621::t0,31::w8::w19::t24,[w1,w5,w4,w13,w17],w5::w2::w20::t26,[w8,w7,w19,w12]]) else (if i < 155 then [[31,w1,615,4587,w9],[31,w1,w0,w2,22323],[31,511,615,w7,w9],[31,615,3578,w0,w3],31::w8::w24::t22,[w1,511,w5,w60,w3],[511,w0,w18,w25,w6]] else [31::w0::8338::t24,[31,w0,w11,w35,w14],511::w0::11990::t2,[511,w8,w9,w18,w6],w0::w2::w57::t31])) else (if i < 158 then (if i < 157 then [31::w1::4832::t0,[31,w0,w37,w11,w20],[31,w8,w2,w24,w13],[340,w0,w2,w10,w18],[w1,w0,w44,w11,w20],w0::w5::6114::t5,[w0,w39,w2,w4,w20],[w0,w34,w2,w4,w19]] else [[31,w1,615,w23,w9],[31,w1,639,w9,w17],31::w1::w57::t0,31::w50::3578::t6,[31,w0,8338,w23,w10],31::w5::w43::t19,[31,w8,w4,w13,w17],[w1,w0,10527,w11,w20],w1::w5::w36::t19,w5::w8::w11::t24,w5::w2::w20::t18]) else (if i < 159 then [[31,w1,615,4256,w9],[31,511,w8,w60,w3],31::w0::w48::t19,w1::w24::t45,[511,w0,w2,w3,27994]] else [[31,w8,w2,22335,w3],w5::w4::w12::t8])))

def b5g20 (i : ℕ) : List (List ℕ) :=
  (if i < 164 then (if i < 162 then (if i < 161 then [[31,375,w0,w7,w13],[31,w1,w5,w4,27994],[31,w1,w32,w16,w17],[31,511,615,w9,w25],[31,w0,w43,w7,w13],[31,w0,w37,15850,w19],[31,w8,w21,w2,w19],[340,w1,w5,w15,w3],[340,w1,w60,w3,w18],[340,w0,w2,w12,w25],511::w5::w7::t12,w0::w8::w42::t5,[w0,w11,w7,w10,w45]] else [[31,w8,w2,22335,w10],[w1,w5,w31,w24,w3],[511,w47,w0,w28,w2],[w2,w23,w10,w26,w22]]) else (if i < 163 then [[31,w0,w33,w2,w23],[31,w59,12262,w2,w4],[w1,w0,w36,w19,w16],[w0,w33,w11,w7,w12]] else [w0::w33::t48,[w5,w8,w40,w2,w7]])) else (if i < 166 then (if i < 165 then [[31,340,w8,w15,w3],[31,w1,w11,w35,w9],31::511::w20::t0,[w1,w0,w36,w11,w13],[w1,w4,w19,w18,w16],[511,w0,13450,w13,32255],511::w5::w7::t0,w0::w2::20324::t16] else [[31,w8,w31,w24,w3],[w0,w37,w7,w4,w22],[w0,w11,w7,w12,w38]]) else (if i < 167 then [[31,w28,w7,w4,w38],[w1,615,w32,w22],[w1,w5,w31,w4,w13],[511,w0,w7,w19,w13],[511,w11,w7,w13,w26],615::w9::t20,[w5,w37,w59,w2,w4],[w8,w4,w23,w3,w22]] else [[31,340,w1,w32,w6],31::3578::w5::t12,31::w8::w23::t12,[511,w51,w0,w15,w3],511::w5::w4::t9])))

def b5g21 (i : ℕ) : List (List ℕ) :=
  (if i < 172 then (if i < 170 then (if i < 169 then [[31,w0,10738,w7,w19],31::w5::w21::t19,w1::w5::w48::t5,[511,w0,w9,w16,w17],[w5,w11,w20,w10],w5::w11::w24::t15] else [[31,35,w1,615,w32],[w1,615,w32,w9,w22],w1::w23::t45,[w0,w43,w39,w7,w3]]) else (if i < 171 then [[31,w8,w31,w4,w13],[w1,w5,w60,w3],[511,w0,w11,w20,w13],[511,w5,w9,w25,w6]] else [[31,408,w1,w55,w9],[31,w1,615,w8,w32],31::3578::w5::t0,[31,w8,w43,w4,w6],[w1,w5,w36,w2,w27],[511,w9,w6,w16,w17],[w0,w43,w39,w7,w10]])) else (if i < 174 then (if i < 173 then [31::w1::3162::t12,[31,w1,w9,w6,w63],31::w8::w48::t5,[w0,w3,w16,w17,w30]] else [[31,w1,615,4287,w9],[31,w1,w4,w25,w16],[31,w0,w43,w20,w17],[31,w8,w2,w4,22045],w1::w5::w60::t3,[w0,w37,15850,w4,w22]]) else (if i < 175 then [[31,w8,w60,w3],[31,w7,w4,w13,w18],[511,w8,w15,w3,w18]] else [[20,w1,27928,w18,w6],24::w1::27935::t0,31::w1::23231::t12])))

def b5g22 (i : ℕ) : List (List ℕ) :=
  (if i < 180 then (if i < 178 then (if i < 177 then [[31,w1,615,999,w32],31::w1::3162::t0,[31,w1,11980,w12,32255],[31,w1,15564,w12,28671],[31,w1,w4,w12,28159],[31,w1,w4,w13,27935],[31,511,3788,w7,w13],[31,511,w9,w38,w6],31::1506::w4::t7,31::3558::w4::t28,[31,w0,w7,w4,22335],31::w7::w24::t21,w1::1055::w4::t7,[511,w7,w4,w3,w18]] else [[31,w1,w4,w18,w17],[31,w0,w42,w2,w23],31::w0::w43::t24,31::w8::w60::t3,[w1,w5,w4,w10,w16],[511,w0,w11,w57,w3],[511,w0,w54,w3],[w5,w8,w2,18944,w3]]) else (if i < 179 then [[22,w1,w0,9352,w10],[30,w1,w0,9344,w10],[31,w1,w9,28696,w6],[31,w50,w3,w14,w27],31::w7::w24::t29,476::w1::w5::t2] else [31::340::w60::t21,[31,w1,615,w5,w32],31::w1::23231::t0,[31,615,w5,w9,w14],31::1506::w4::t23,[31,w0,w43,w23,w10],[w1,w5,w36,w4,w6],[511,w0,w20,w41,w3],w47::w0::w2::t18])) else (if i < 182 then (if i < 181 then [[31,w0,w33,w2,14314],[31,w0,w33,w7,13960],[w0,w36,w11,w14],w5::w8::w15::t7] else [[31,w5,w49,w2,w14],[31,w5,w2,w4,22045],[31,w8,w4,w10,w16],[31,w7,w4,w13,w25],2310::w5::w8::t5,w5::w8::w15::t17]) else (if i < 183 then [31::476::w8::t2,[31,w1,w50,w32,w6],[31,w1,w32,w24,w6],31::w50::t34,[31,w8,w21,w4,w6],[31,w8,w7,w12,w27],31::w24::t34,[w1,w0,w2,22335,w22],511::w0::w23::t14,[3456,w0,w7,w3,w22],[w0,w7,w19,w13],w5::w7::w4::t7,w5::w4::w41::t15,[w11,w7,w13,w26]] else [476::w1::w0::t14,[w1,w0,w19,w12,30120],[511,w0,w2,w3,31669],511::w0::w19::t24,[511,w11,w23,w3,w26],[w0,w15,w10,w38,w22],w5::w8::w15::t23,w5::w7::w4::t17])))

def b5g23 (i : ℕ) : List (List ℕ) :=
  (if i < 188 then (if i < 186 then (if i < 185 then [[31,w0,w7,w52,w25],[31,w7,w52,w10,w26],w1::w5::15500::t7,2143::w8::t35,2534::w5::t35,[w0,w36,w34,w11,w12],[w0,w15,w12,w45,w14]] else [[31,340,w1,w55,w6],[31,w8,w7,w4,w35],[w1,w5,w11,w4,w35],[w1,w5,w11,w10,w27],[w1,w5,w4,w12,w17],w0::w36::w34::t25,w5::w7::w4::t23]) else (if i < 187 then [[31,w1,w0,18979,w3],[31,w0,w37,w31,w4],[31,w0,w7,w3,29311],[31,w8,w58,w2],[w1,w0,w44,w31,w4],w0::w43::w39::t19,[w0,w39,w37,w2,w4],[w0,w11,w20,w13]] else [31::w8::15560::t23,[31,6114,w2,w10,w26],[w1,615,w55,w9,w22],[w1,w0,w21,w39,w2],[511,w0,w2,w3,31609],511::w11::w4::t21,2143::w8::t54,[3487,w0,w8,w7,w3]])) else (if i < 190 then (if i < 189 then [[31,w1,w4,w3,27994],[31,w0,w48,w37,w2],[31,w8,w28,w7,w24],[31,w2,w57,w10,w9],[w1,w5,w28,w11,w24]] else [[31,w8,w4,w12,w17],31::w41::t34,511::w0::w41::t9,511::w5::w15::t21,[w5,w2,w7,w20,w13]]) else (if i < 191 then [[31,615,w32,w14],[31,w29,w46,w7,w4],511::w5::w46::t19,3487::t42,3578::w0::t14,w0::w7::w52::t31,w5::7908::t53] else [[31,w1,w47,w28,w4],511::w5::10496::t19,w0::w5::6114::t10])))

def b5g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then (if i < 194 then (if i < 193 then [31::999::w7::t0,[31,w0,w43,w7,w12],w51::w5::w8::t5,w0::w8::w42::t13,[w0,w33,6114,w2,w11]] else [[31,w1,w32,w23,w6],[31,615,w32,w9,w14],[w0,w44,w11,w4,w14],[w0,w39,w7,w3],[w0,w7,w41,19426,w12]]) else (if i < 195 then [[31,w0,w37,15871,w4],[31,w0,w2,22515,w14],31::4256::t34,[31,w4,w20,w25,w17],[w5,w36,w2,w4,w14]] else [[31,w0,w21,w2,w57],[w1,w0,w11,w57,w12],[w0,w39,w7,w10]])) else (if i < 198 then (if i < 197 then [[31,511,w32,w25,w6],[31,w0,w2,w24,22045],[31,w8,w21,7757,w15],[w0,w34,w11,w12],[w5,w8,w2,w13,w30],[w5,w40,w2,w4,w14]] else [[31,w1,w24,w9,w16],[31,w8,w49,w7],w1::w0::4060::t14,[w1,w5,w49,w11],w0::w34::t25]) else (if i < 199 then [[31,w51,w29,w2,w9],[31,w0,w20,w10,29849],[31,w2,w20,w57,w10],31::w4::w23::t21,[w1,w0,w36,w11,22515],[w0,w36,w34,w2,w19],[w0,w44,w34,w2,w4]] else [[31,w1,615,639,w32],[31,w1,w32,w60,w3],[31,615,639,w9,w14],[31,w8,w58,w2,w19],[w1,w0,w36,w11,w10]])))

def b5g25 (i : ℕ) : List (List ℕ) :=
  (if i < 204 then (if i < 202 then (if i < 201 then [[31,w1,w8,w35,w6],31::w4::w23::t29,w1::w5::w48::t13,[w5,w2,w4,w20,w13]] else [[31,w21,w2,w23,w26],[w1,w0,w19,w23,w12],w1::w5::w48::t2,[511,w5,w8,w28,w15],[w0,w8,w7,w41,w12],[w0,w44,15519,w4,w14]]) else (if i < 203 then [[31,w0,w40,w34,w2],[31,w0,w2,w53,27123],[31,w34,w2,w4,w18],w32::t52] else [31::w1::3480::t12,[31,3462,w0,w7,w12],[31,w2,w10,w9,w63],[511,w5,w28,w7,w4]])) else (if i < 206 then (if i < 205 then [[31,w1,w8,w49,w11],[31,w1,w58,11990,w2],[31,w1,w31,27988,w6],[31,3462,w0,w7,w3],31::w0::5644::t19,[31,w0,w2,w62,w12],31::w8::w48::t13,[w1,511,w4,w9,w16],w0::w7::w41::t7] else [31::3487::t42,[31,w0,w2,w62,w3],31::w8::w48::t2,[31,12262,w2,w4,22045],w0::w7::w41::t17,w32::w9::t52,w28::w15::w26::t20]) else (if i < 207 then [31::476::t42,[31,3578,w0,w19,w3],[31,w0,w29,w54,w3],[31,w0,w43,w7,22335],[31,w0,w7,20324,w10]] else [31::w1::3480::t0,[31,w8,w2,w54,w3],w1::639::w11::t0,[w1,3480,3487,w0,w3],[w0,w21,w2,w23,w22],w0::w7::w24::t31,w0::w7::w41::t23])))

def b5g26 (i : ℕ) : List (List ℕ) :=
  (if i < 212 then (if i < 210 then (if i < 209 then [[31,w1,w5,w49,w7],[31,w1,w5,w35,w6],[31,w1,w36,w18,w16],[31,w1,w24,w9,w17],[31,w0,w39,w7,w3],[31,w0,w10,29849,w17],[31,w7,w41,w10,w26],w0::8351::w7::t7,w0::8682::w11::t7] else [[31,w8,w2,w54,w10],[31,w7,w4,w10,w18],[w0,w8,w11,w23,w12]]) else (if i < 211 then [[31,w0,w39,w7,w10],[31,w0,w11,w57,w10],[31,w8,w28,w4,w23],3578::w0::w5::t25,w0::w39::t19,[w0,w34,w2,w19],[w5,w34,w2,w4,w12]] else [[31,w1,615,w32,w55],[31,w1,w50,w24,w3],[31,615,w55,w9,w14],[31,w43,w37,12262,w2],w5::w34::t38])) else (if i < 214 then (if i < 213 then [[31,408,w0,w9,w17],[31,w0,w20,w41,w10],[1158,w5,w8,w7,w3],[w0,w5,w7,w41,w10],[w0,w29,w7,w19,w12],w0::w29::w7::t14,w0::w11::w23::t7,[w5,w8,w2,26624,w30]] else [[31,w1,w0,17189,w3],[31,w1,w4,w3,31669],[31,w7,w4,w12,w25],[w1,w0,w39,w2,w19],w0::w11::w23::t17]) else (if i < 215 then [[31,w0,w21,w52,w23],[w1,w0,w48,w11,w4],w0::w11::14056::t16] else [[31,w1,w0,17189,w10],[31,w0,w5,w58,w7],31::w5::w32::t8,w1::3162::w0::t25,[w1,w9,w18,w6,w30],w0::w11::w23::t23,w5::w8::w15::t26])))

def b5g27 (i : ℕ) : List (List ℕ) :=
  (if i < 220 then (if i < 218 then (if i < 217 then [[31,w1,w2,w35,w18],[31,w51,w8,w2,w18],[31,w0,w19,w23,w10],[31,w11,w23,w10,w26],w1::w5::w36::t28,[w1,w5,w2,w24,26943],[w1,w5,w2,w61,w35],[w1,w29,w4,w12,w6],2310::w5::w8::t10,2310::w5::t35,[w0,w43,w39,w37,w2],[w0,w11,w23,18975,w10]] else [[31,w1,w4,w3,31609],[31,w46,w7,w4,w38],[w1,3162,w0,w11,w10],[w0,w11,w7,19426,w12],w5::w7::w4::t26]) else (if i < 219 then [[511,w0,w2,24309,w3]] else [[340,w1,511,w18,w6],[w1,511,615,w9,w16],[w0,w29,w11,w20,w10],[w5,w8,w2,w13,w6],w5::w8::w15::t18])) else (if i < 222 then (if i < 221 then [31::w0::4060::t9,w47::w5::w8::t25,[w0,w5,w11,w23,w10],w0::w11::w24::t16] else [[31,w5,w43,w7,w4],[w1,w5,w36,w7,w4],w50::w0::w11::t15,w5::w7::w4::t18]) else (if i < 223 then [[31,w0,w48,w7,w4],31::w8::w43::t22,511::w11::w23::t3,w51::w8::t54] else [[31,w1,w0,17009,w12],[31,w0,w21,w15,w38],[31,w5,w2,w35,w14],w1::3687::t45,w55::w9::t52])))

def b5g28 (i : ℕ) : List (List ℕ) :=
  (if i < 228 then (if i < 226 then (if i < 225 then [[31,w1,615,1023,w9],[31,w1,639,999,w9],[31,w1,w0,17009,w3],31::w5::w37::t19,[w1,w5,w21,w11,w4],w1::w5::w44::t19,511::w47::w7::t6,w51::w5::w8::t13,w32::w15::w3::t20] else [31::w0::w39::t19,31::w0::w34::t19,[31,w8,w36,w7,w4],w1::w5::10527::t19,[511,w0,w28,w7,w41]]) else (if i < 227 then [31::408::w0::t24,[31,511,4060,w7,w3],[31,w0,w2,18453,w13],[w1,w0,w58,w39,w2],615::w2::w9::t20] else [[31,w1,w3,28707,w6],[31,511,w4,w9,w17],[31,w8,w40,w7,w4],[w1,w0,w2,w19,27100],[511,w5,w2,w25,w6],w0::w29::w11::t9])) else (if i < 230 then (if i < 229 then [[31,w8,w21,w11,w4],[31,w7,w9,w6,w30],w5::w8::w31::t1] else [[511,w8,w3,w16,w27],w0::w4::w23::t31]) else (if i < 231 then [[31,3480,3578,w0,w3],[31,w0,w43,w37,w15],[31,w0,w7,22335],[31,w5,w8,w21,w15],[w1,w0,w11,18711,w18]] else [[31,w1,w0,4773,w2],[31,w29,w4,w10,w6]])))

def b5g29 (i : ℕ) : List (List ℕ) :=
  (if i < 236 then (if i < 234 then (if i < 233 then [[31,w5,w21,w7,w4],w1::w5::w36::t5,[w0,w11,w7,18975,w10],[w5,w8,w2,w10,28703]] else [[31,w1,w20,w18,w16],[31,w0,w21,6114,w2],[31,w29,w7,w24,w3],[511,w0,w28,w11,w23],[511,w8,w9,w6,w16]]) else (if i < 235 then [[31,w1,w5,w54,w25],[31,w0,5644,w37,w2],[31,w8,w2,w60,w3],[31,w9,w25,w6,w30],[w1,511,w0,w49,w11],[w0,w11,w7,w13,w30],w0::w4::w41::t16] else [[31,w1,w0,4713,w2],[31,w0,10510,w34,w2],204::w5::w7::t6,[340,w1,w18,w6],w1::4847::t45])) else (if i < 238 then (if i < 237 then [[31,w1,615,w29,w9],[31,w0,w43,w7,w24],[w1,w0,w42,w40,w2]] else [[31,w0,19426,w3,32392],[w1,w0,18975,w3,32392],[w1,w5,w4,18944,w3],[511,w0,w2,w54,w3],[w0,w2,18975,19426,w3],[w5,w8,w2,w3,32392]]) else (if i < 239 then [[31,340,511,w25,w6],[31,w1,w29,w49,w2],31::511::517::t0,31::w50::3578::t12,[31,w29,w7,w4,w13],[340,w1,w9,w18,w6],[511,w5,w2,w20,w13]] else [[31,35,w8,w7,w3],[31,w0,w34,w2,w27],[31,w0,w2,w20,27100],[31,w8,w46,w7,w24],[31,w8,w7,w35],35::w1::w5::t25,[w1,w5,w46,w11,w24],[w1,w5,w11,w35],w0::w7::w41::t26])))

def b5g30 (i : ℕ) : List (List ℕ) :=
  (if i < 244 then (if i < 242 then (if i < 241 then [[31,w1,15564,w13,w18],[31,1024,w43,w37,w4],[31,w5,w8,w54,w3],[31,w8,w2,w4,22335],[31,w7,w24,w10,w9],[w1,w0,w36,w11,w24],w0::8458::w11::t7,[w0,w36,w44,w34,w2],[w0,w39,w37,w2]] else [31::w1::3487::t6,[31,w1,w0,w49,w41],[31,w8,w4,18944,w3]]) else (if i < 243 then [[31,w1,w47,w46,w4],[31,511,615,w9,w17],[31,511,w0,w49,w7],31::w50::3578::t0,[31,w5,w8,w54,w10],[31,4060,w7,w3],[31,w8,7757,w2,w17],[31,w8,w2,w3,32427],w1::w5::w20::t14] else [[31,w0,9366,w7,w3],[31,w0,w58,w7,w3],[31,w7,w4,w13,w9],[3456,3487,w0,w7,w3],w0::w7::w41::t18])) else (if i < 246 then (if i < 245 then [31::w1::18944::t0,[w1,w0,w33,w2,w19],[w1,w5,w4,w18,w16],[511,615,w5,w8,w3],[511,w5,w8,w33,w2]] else [[31,w1,w0,w49,w23],[31,w0,9366,w7,w10],[31,w0,w58,w7,w10],w5::w8::w7::t28]) else (if i < 247 then [31::386::3140::t13,31::450::3076::t13,[31,w1,w8,w11,w35],[31,511,w0,w56,w6],31::w43::w7::t29,[31,w4,w23,w57,w10],w1::3480::w0::t25,[w1,w0,w59,w2,w19],[w1,w5,w2,w13,w63],[511,w0,w37,w2,w19],[w0,w2,w7,w13,w45],[w5,w8,w2,w3,32528],[w5,w8,w7,w19,w12],w5::w8::w7::t14] else [[31,w1,3687,w32,w6],[31,w0,w21,w7,w24],[31,w0,w43,w7,w23],[31,w0,w34,w4,w6],31::3687::t34,31::w32::w55::t8,w0::w11::w23::t26])))

def b5g31 (i : ℕ) : List (List ℕ) :=
  (if i < 252 then (if i < 250 then (if i < 249 then [[31,w1,517,w4,w25],[31,w37,12262,w2,w19],w1::w5::15564::t7,[511,w5,w3,w17,w27],615::w3::w26::t20,[w5,w36,w2,w14]] else [31::3578::t6]) else (if i < 251 then [[31,68,w1,1160,w13],[31,136,w1,1092,w13],[31,204,w1,1024,w13],[31,w1,w5,w7,w35],[31,615,w32,w2,w14],[31,w8,w2,w13,w63],3487::w0::w2::t9,3578::w0::w2::t14,[w0,w43,w39,w7,w4],[w0,w11,w7,26624,w30]] else [[31,w1,615,w19,w9],[31,w1,615,w20,w9],[31,w1,w50,w4,w10],[31,w1,w19,w25,w17],[511,w11,w4,w10,w9],2310::w5::w2::t26,3487::w0::w7::t1,w0::w11::w23::t18,w5::w2::w31::t21])) else (if i < 254 then (if i < 253 then [[31,w1,608,w4,w18],31::w1::3578::t6,[31,999,w2,w10,w26],31::w8::15564::t7,[w1,511,w0,w48,w11],[511,w0,w42,6114,w2],511::w5::w9::t27,[w0,w8,w33,w2,w11],[w0,w44,w34,w2],[w0,w37,w2,w24,w22],w5::w36::w34::t13,w29::w11::w7::t3] else [[31,w8,w7,16672,w3],[w1,w5,w11,w53,w3],[w0,w11,w7,w3,28672],[w5,w8,w11,w20,w10],w5::w36::w34::t2]) else (if i < 255 then [[31,340,w25,w6],[31,517,3456,w0,w3],31::517::w8::t6,[31,3480,w0,w7,w3],[31,w0,w21,w7,w41],[511,w5,w46,w7,w4],w51::w8::w2::t26,[w5,w2,w20,w13]] else [[31,w1,615,w9,w45],[31,w1,w0,13483,w35],[31,w1,3687,w2,w35],[31,w1,3687,13483,w3],[31,w1,w9,w6,32359],[31,w0,w39,w37,w2],31::w8::15564::t23,31::w29::w4::t24,[w1,w0,w44,w34,w2]])))

def b5 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then b5g0 i else b5g1 i) else (if (i / 8) < 3 then b5g2 i else b5g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then b5g4 i else b5g5 i) else (if (i / 8) < 7 then b5g6 i else b5g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then b5g8 i else b5g9 i) else (if (i / 8) < 11 then b5g10 i else b5g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then b5g12 i else b5g13 i) else (if (i / 8) < 15 then b5g14 i else b5g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then b5g16 i else b5g17 i) else (if (i / 8) < 19 then b5g18 i else b5g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then b5g20 i else b5g21 i) else (if (i / 8) < 23 then b5g22 i else b5g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b5g24 i else b5g25 i) else (if (i / 8) < 27 then b5g26 i else b5g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then b5g28 i else b5g29 i) else (if (i / 8) < 31 then b5g30 i else b5g31 i)))))

def b6g0 (i : ℕ) : List (List ℕ) :=
  (if i < 4 then (if i < 2 then (if i < 1 then [[31,w1,608,w0,w2,w18],31::w1::615::w55::t0,31::w1::3578::t32,[31,w1,w0,w28,w11,w24],[31,w1,w2,w13,w26,w30],31::w1::w11::w23::t3,31::511::w3::w26::t27,[31,w5,w3,w6,w14,w27],[31,w40,w2,w12,w26,w14],[31,w15,w12,w26,w14],[w1,517,w0,w2,w3,w22],w1::w51::w0::w5::t5,[w1,w0,w2,w4,w19,w13]] else [31::w1::517::t0,31::w1::w0::4105::t13,31::511::w0::w15::t21,[31,511,w15,w3,w10,w26],[31,w40,w2,w3,w26,w14],[w1,w0,w2,w19,w41,w12]]) else (if i < 3 then [[31,w1,511,w32,w6],31::w1::w47::w7::t6,[31,w1,w0,w33,w2,w16],31::511::w0::w46::t19,31::511::w8::w15::t3,31::517::w0::w8::t2,31::w0::7908::t53,w1::517::w0::w2::t31,[w1,w0,w33,w2,w11,w13],w0::w11::w4::t16] else [[31,w1,615,w0,w19,w3],[31,w1,615,w0,w20,w3],[31,w1,615,w11,w3,w26],[31,w1,w0,w28,w7,w41],31::511::w0::10496::t19,31::w0::w29::w2::t24,31::w0::7908::t47,511::w0::w11::t49,[w0,w2,w11,w3,w10,w30]])) else (if i < 6 then (if i < 5 then [31::w1::999::t0,31::w1::w0::4060::t2,[31,w1,w0,w21,7757,w15],31::511::w7::w4::t3,31::517::w0::w8::t10,[31,w0,w8,w2,18975,w3],[w1,w0,w5,w2,w13,w30],511::w0::w5::t39,w0::w5::w40::t53,w0::w5::w15::t16] else [31::w1::511::w32::t0,[31,w1,511,w28,w15,w26],[31,w1,615,w9,w17],[31,w1,w0,w49,w7],[31,w1,w0,w2,18453,w12],[31,w1,w0,w35,w6],31::w1::w5::w29::t0,[31,w1,w5,w2,w25,w6],[31,w47,w0,w2,w7,w10],[31,w5,w46,w2,w4,w14],511::w0::w5::w15::t4,w0::w5::w40::t47]) else (if i < 7 then [[31,w1,1160,w0,w29,w13],31::w1::w51::w2::t21,31::w1::w0::8338::t9,31::w1::w0::9352::t30,[31,w0,w36,w2,w4,w14],[31,w0,w2,w10,w38,w6],[31,w5,w8,w7,w19,w3],[w1,511,w0,10256,w2,w19]] else [[31,w1,517,w0,w2,w56],[31,w1,517,w0,w52,w3],[31,w1,615,w0,w3,w45],[31,w1,w0,w58,w2,w19],[31,w1,w0,w3,w6,32359],[31,w1,w8,w3,w16,w27],[31,w1,7757,w2,w10,w9],31::w1::w4::w23::t3,31::517::999::t32,[31,615,w0,w8,w7,w3],[31,w0,w21,w2,w7,w12],31::w0::w11::w23::t4,[31,w0,w7,w4,16883,w3],31::w29::w2::t49,[w1,511,w0,w28,w11,w4],[w1,511,w5,w2,w3,w63],w1::615::w0::w5::t25,[w1,w0,w5,w2,16672,w12],[w1,w0,w28,w2,w11,w30],[511,w0,w5,w2,w3,29154],[511,w0,w2,w7,w3,w45],w0::w11::w7::t26])))

def b6g1 (i : ℕ) : List (List ℕ) :=
  (if i < 12 then (if i < 10 then (if i < 9 then [31::w1::w51::w2::t29,[31,w1,w0,w42,w2,w9],31::w1::w0::8338::t22,[31,w1,w0,w2,18711,w13],[31,w0,w8,w2,w13,w30],[31,w0,w40,w2,w4,w14],w1::w5::w36::t13] else [[31,w1,517,w0,w52,w10],[31,w1,615,w9,w27],[31,w1,w0,w49,w11],[31,w1,w0,w3,28672,29832],[31,w1,w0,w56,w6],31::517::999::w0::t10,[31,w0,w2,w20,w24,w10],[w1,511,w0,w5,w28,w15],w1::w5::w36::t2]) else (if i < 11 then [[31,w0,w33,w2,w7,w13],[31,w0,w2,w23,w10,w9],31::w0::w4::w20::t22,[31,w8,w7,w4,w24,w3],w1::w50::w0::w11::t1,[w1,w0,w2,w53,w3,w22],[w1,w5,w11,w4,w24,w3],w0::w8::w2::w20::t31,w0::w15::w3::w9::t20] else [[31,w1,w0,w28,w11,w23],31::w1::w0::18975::t1,[31,w1,w8,w9,w6,w16],[31,w1,w29,w28,w2,w4],[31,w1,w11,w4,20324,w3],[31,511,w8,w2,w3,w63],[340,w1,w2,w3,w18],[w1,w0,w11,w4,w61,w3],[511,w0,w8,w2,w3,28703],w0::w11::w7::t18])) else (if i < 14 then (if i < 13 then [31::w1::w0::w48::t13,[31,615,999,w0,w7,w3],31::w0::w32::t8,[31,w0,w33,6114,w2],[31,w0,w2,w4,w20,w13],[w1,615,w0,w2,w9,w22],[w1,w0,w33,w42,w2],w1::w0::w2::18944::t11] else [[31,w1,2935,w0,w29,w3],31::w1::w0::w48::t2,[31,511,w0,w8,w28,w15],[31,w5,w8,w2,w10,w6]]) else (if i < 15 then [31::340::511::w2::t21,31::w1::w0::3687::t14,[31,w1,w0,w28,w4,w41],[31,w1,w21,w2,w4,w9],31::w51::w8::t37,[31,w0,w8,w2,w53,w10],[31,w0,w8,w2,w25,w17],31::w0::w4::w23::t4,[31,w8,w2,w10,w26,w17],[340,w1,w2,w3,w9,w18],511::w51::w0::w5::t2] else [30::w1::w0::w2::t29,[31,408,w1,615,w0,w3],[31,w1,615,w0,w3,w38],[31,w1,615,3687,w2,w9],[31,w1,w0,w2,w54,w3],[31,w1,w0,w15,w10,w18],[31,w1,w8,w49,w2,w4],[31,w1,w36,w2,w4,w9],[31,511,w0,w28,w7,w4],31::w0::w32::t34,[31,w0,w28,w2,w7,w30],31::w29::w7::t6,w1::615::w2::t45,[w1,w0,w2,w11,w3,w63],[511,w5,w2,w20,w3]])))

def b6g2 (i : ℕ) : List (List ℕ) :=
  (if i < 20 then (if i < 18 then (if i < 17 then [[31,w1,w0,w2,w24,27123],[31,w1,w0,w2,16883,w35],[31,w1,w2,26624,w26,w30],[w1,615,w0,w4,w3,w22]] else [31::w1::615::t41,[31,w1,w0,w2,w54,w10],[w1,w5,w11,w4,w41,w3]]) else (if i < 19 then [[31,w1,w0,w28,w4,w23],[31,w0,w43,w7,w4],[31,w0,w2,w18,w16,w14],w1::511::615::w0::t13,[w0,w8,w2,w3,w17,w22]] else [31::w1::615::3687::t6,31::w1::w0::w53::t1,31::w1::w0::16672::t1,[31,w1,w0,w15,w12,w25],[31,w1,w8,w2,w24,w35],[31,w1,w21,w15,w26],[31,w1,w15,w12,w10,w26],31::3456::w0::w8::t9,[w0,w8,w7,w3,w6,w22]])) else (if i < 22 then (if i < 21 then [31::35::w0::t47,[31,w1,639,w2,w3,w26],31::w1::w5::w19::t0,[31,w1,w8,w15,w12,w9],31::w1::w2::18944::t3,[31,w0,w46,w2,w24,w14],[31,w0,w2,w20,w23,w10],[31,w0,w2,w35,w14],[w1,511,w0,w2,w18,w6],[w1,w0,w5,w2,26624,w30],[w0,w8,w2,w10,w17,w22]] else [[31,w0,w37,w2,w4,22045],[31,w0,w37,w2,w19],31::w0::w37::t19,[31,w8,w46,w7,w4],31::w8::w7::w4::t24,[w1,w0,w44,w2,w19],w1::w0::w11::w4::t26,[w1,w5,w46,w11,w4],[w1,w9,w6,w27,w22]]) else (if i < 23 then [[31,258,w0,w2,w13,w18],[31,322,w0,w2,w12,28671],[31,375,w1,w0,w15,w13],[31,w1,615,w5,w8,w3],[31,w1,w0,8200,w18,w16],[31,w1,w0,9224,w12,32735],31::w1::w0::16883::t1,[31,w1,w40,w15,w26],[31,511,w0,w2,w3,w56],[31,w0,w21,w11,w7],[31,w0,w34,w2,w4,w12],[31,w7,w4,w10,w9],[w1,w0,w5,w2,w12,28672],[w1,w0,w36,w11,w4],[w0,w8,w2,w10,w38,w22]] else [31::w1::511::w55::t0,[31,w1,w5,w49,w2,w4],[31,w1,w15,w3,w26,w30],31::w0::w34::t38,[31,w0,w2,w7,w3,w63],w1::w0::w5::w15::t26])))

def b6g3 (i : ℕ) : List (List ℕ) :=
  (if i < 28 then (if i < 26 then (if i < 25 then [[31,35,w1,w9,w6,w27],[31,w1,511,w0,9352,w13],[31,w1,511,w32,w15,w3],[31,w1,511,w9,w6,w30],31::w1::517::w9::t27,[31,w1,w47,w0,w19,w3],[31,w1,w51,w0,w2,w18],[31,w1,w0,w37,w2,w19],[31,w1,w5,w9,w45,w6],[31,w1,4256,w9,w18,w6],31::w1::4847::w55::t0,31::w1::w11::w41::t0,31::w1::w4::w24::t0,[31,1158,w0,w8,w7,w3],[31,w0,w8,w2,26624,w30]] else [31::w1::w0::3687::t9,[31,w1,w0,w43,w11,w4],31::w1::w8::w24::t1,[w1,w0,w5,w2,w12,29154],[w1,w0,w21,w15,w22],w1::w0::w11::w4::t18]) else (if i < 27 then [[31,w1,511,615,w2,w9],[31,w1,615,w0,w31,w3],[31,w1,w0,w33,w2,w31],[31,w1,w0,9224,w18,w16],[31,w1,w5,w3,w17,w27],[w0,w5,w2,w12,w16,w14]] else [31::w1::639::t0,[31,w1,w0,w53,w3,29849],[31,w1,w5,w2,w24,w35],[31,w1,w2,w53,w57,w3],[31,w0,w8,w21,w15],31::w0::w8::w15::t26,[31,w0,w2,w53,16883,w3],31::w0::w2::18944::t4,w1::615::639::w0::t25,w1::w50::w0::w5::t14,[w1,w0,w5,w2,w13,w6],w1::w0::w5::w15::t18,[w1,w0,w3,w38,w6,w22],w0::w5::w2::w19::t16,[w0,w5,w2,w3,w16,w14]])) else (if i < 30 then (if i < 29 then [[31,w1,w0,w42,w2,w17],31::w1::w0::w36::t28,[31,w1,w0,w2,w24,26943],[31,w1,w0,w2,w61,w35],[31,w1,w8,w46,w11,w4],31::2310::w0::w8::t10,31::2310::t56,w1::w47::w0::w5::t25,w1::w51::w0::t43,511::w5::w8::w2::t21] else [31::w1::w0::w36::t14,[31,w1,w2,w35,w9],[31,w1,w11,w4,w10,w9],31::2310::w0::t43,[31,w0,w8,w2,w10,28672],[31,w0,w21,w7,w4],31::w0::w7::w4::t26]) else (if i < 31 then [31::340::w2::t21,31::w1::511::1092::t5,31::w1::w5::w9::t27,[31,w1,w4,w12,w18,w16],[31,w0,w2,w23,w3,w38],[31,w9,w6,w16,w14],w1::w51::w0::t54,[511,w0,w3,w16,w17]] else [[31,w1,w0,w28,w2,18944],[31,w1,w5,w15,w10,w9],[31,w1,w4,w3,w18,w16],[31,w0,w8,w2,w13,w6],31::w0::w8::w15::t18,[w0,w5,w2,w12,w45,w14]])))

def b6g4 (i : ℕ) : List (List ℕ) :=
  (if i < 36 then (if i < 34 then (if i < 33 then [[18,w1,w0,w2,w13,w25],[22,w1,w0,w2,w10,28671],31::375::w1::t41,[31,w1,w0,w35,w6,w27],31::w1::w0::w56::t27,[31,w1,w5,w46,w7,w4],31::w1::3687::t51,[31,w1,w31,w3,w26,w6],31::999::w0::t39,w1::511::w5::w2::t12,w1::639::w0::t44,w1::w51::w0::w5::t13,[511,w0,w8,w2,w12,w6],[511,w0,w8,w11,w20,w3]] else [[31,340,w2,w3,w9,w25],[31,w1,w0,w21,w15,w13],[31,w1,w0,w36,w7,w4],31::w1::w5::w24::t1,31::511::615::w0::t10,31::615::w0::w11::t15,31::w0::w7::w4::t18]) else (if i < 35 then [31::w1::w0::w61::t1,[31,w1,w0,w3,28672,w6],31::608::w0::t53,31::w0::w32::w15::t15,31::w0::w2::16672::t15,[w1,w0,w33,w2,w11,w12],[w0,w37,w2,w4,w22]] else [[31,w1,w0,w2,w3,29671],[31,w1,w8,w15,w3,w45],31::w1::w2::18975::t3,31::608::w0::t47,[31,w0,w8,w29,w21,w2],w1::w0::w33::w2::t25])) else (if i < 38 then (if i < 37 then [[31,w1,615,w0,w32,w2],[31,w1,w0,w21,w11,w4],[31,w1,w0,w40,w15,w13],31::w1::w0::w44::t19,[31,w1,w0,w2,w4,22515],[31,w1,w0,w2,w12,w35],31::511::w8::w2::t12,[31,615,w0,w2,w9,w14],[31,w5,w29,w2,w10,w9],w1::511::w5::w2::t0,w1::w0::w5::w31::t1,[511,w0,w5,w7,w19,w3]] else [31::w1::w0::10527::t19,[31,w1,w7,w4,w3,w45],31::w5::w8::w2::t24,[w1,511,w0,w3,w16,w27],[w1,615,w3,w26,w6,w22],511::w47::t32,[w5,w8,w2,w7,w12]]) else (if i < 39 then [31::w1::511::3140::t5,[31,w1,w0,w5,w21,w15],[31,w1,w0,w49,w2,w24],31::w1::27935::t0,31::w0::8338::w7::t4,[w1,511,w0,w2,w19,w13],[w1,1092,w2,w11,w31,w12],[w1,w0,w21,w2,w9,w22]] else [[31,w1,615,w32,w2,w6],[31,w1,w0,w2,w35,w10],[31,511,w0,w2,w25,w6],31::615::w2::t34,31::w0::w19::t40,31::w11::w3::w26::t8,204::w1::w0::w11::t6,w1::w5::w4::w3::t28])))

def b6g5 (i : ℕ) : List (List ℕ) :=
  (if i < 44 then (if i < 42 then (if i < 41 then [31::68::w1::w29::t5,[31,w1,511,1024,w4,w13],[31,w1,w51,w5,w2,w9],[31,w1,w0,10738,w2,w19],[31,w1,w0,w2,w12,w56],31::w1::w2::w24::t30,[31,w1,w9,w6,w30],31::511::w8::w2::t0,31::615::w0::w4::t15,31::w0::w8::w31::t1,[31,w0,w2,w7,w10,w45],[31,w8,w2,w19,w10],w1::511::w5::w4::t1,[511,w0,w11,w7,w41,w3]] else [[31,w1,w2,w24,w3,w18],31::w1::28146::t0,[w1,511,w0,w9,w6,w16],[w1,w5,w2,w24,w61,w3]]) else (if i < 43 then [[31,w1,w0,w2,w60,w3],[31,w1,w18,w25,w6],[31,w0,w33,w2,w7,w12],31::w0::w2::18975::t4,[31,w7,w4,w3,w38]] else [31::w1::w2::w53::t3,31::w0::w32::t53,[31,w0,w33,w2,w7,w3],31::w0::w3::w45::t8,31::w8::w7::w4::t21,[w1,615,w0,3687,w3,w22],[511,w0,w5,w2,w10,w6],w0::w5::w11::t40])) else (if i < 46 then (if i < 45 then [[31,w1,511,w0,w2,28159],31::w1::1535::t41,[31,w1,w0,w29,w15,w13],31::w1::w0::w36::t5,[31,w1,w0,w12,27511,w18],31::511::1506::t41,31::511::w8::w4::t1,[31,w0,w8,w2,w10,28703],w1::511::1055::t41,511::w51::w0::t37,511::w0::w11::w7::t24,[w0,w2,w3,w14,w27,w22]] else [[31,w1,w0,w7,w18,w16],[31,w1,w32,w6,w27],[31,w1,w9,w18,w25,w6],[31,w0,w2,w7,w12,w38],[31,w9,w6,w14,w27],[w1,w0,w3,w6,w16,w30]]) else (if i < 47 then [[31,w1,w0,w28,w2,18975],[31,w1,w0,w3,31744,w6],[31,w1,w2,w4,w13,w18],[511,w0,w8,w2,w11,w13],w0::w2::w20::w3::t31] else [[31,35,w1,w0,w7,w3],31::204::w0::w7::t6,31::340::w1::511::t0,[31,w1,w0,w46,w7,w24],[31,w1,w0,w7,w35],[31,w1,w4,w18,w6],[31,511,w0,w21,w15,w3]])))

def b6g6 (i : ℕ) : List (List ℕ) :=
  (if i < 52 then (if i < 50 then (if i < 49 then [[31,w1,511,615,w3,w26],[31,w1,511,w33,w2,w26],31::w1::2116::w29::t5,[31,w1,w0,w5,w54,w3],[31,w1,w0,w2,w4,22335],[31,w1,w32,w9,w6,w27],[31,w5,w2,w20,w10],31::w5::w2::w24::t15,w0::w2::w9::t52] else [[31,w1,w0,w4,18944,w3],[31,w1,w0,w15,w13,w9],[31,w1,w0,w3,28703,w6],[31,1092,w2,w7,w31,w10],[31,w0,w8,w2,w3,32392],31::w0::w2::w61::t15,w1::w5::w2::w24::t11]) else (if i < 51 then [[31,w1,511,3480,w0,w3],[31,w1,w0,w5,w54,w10],[31,w1,w0,7757,w2,w17],[31,w1,w0,w2,w3,32427],[31,w1,w2,w3,w26,32528],[31,w1,w4,w9,w18,w6],[31,511,w0,w2,w20,w13],31::639::w0::t47,31::w0::w8::w21::t19,31::w0::w2::w53::t4,[w1,511,w0,w15,w12,w9],[511,w0,w5,w2,w7,w13],[w0,w2,w11,w12,w18,w14]] else [31::35::w1::w0::t25,[31,w1,w0,w46,w11,w24],[31,w1,w0,w11,w35],[31,w1,w5,w15,w3,w38],[31,w1,w55,w9,w6,w16],[w0,w2,w11,w3,w18,w14]])) else (if i < 54 then (if i < 53 then [[31,w1,w0,w33,w2,13960],[31,w0,w40,w15,w14],[w1,511,615,w0,w5,w3],[w1,511,w0,w5,w33,w2],w0::w4::w3::t52] else [[31,w1,w47,w0,w2,27994],31::w1::w0::w20::t28]) else (if i < 55 then [[31,w1,615,w2,w9,w16],[31,w1,w0,w28,w2,w53],[31,w1,w0,w28,w2,16672],31::w1::w0::w20::t14,[31,w1,w8,w2,w12,w27],[31,w1,w4,w25,w6],[31,w5,w8,w2,w10,w18],[w1,w0,w5,w2,w3,32528],[w1,w0,w5,w7,w19,w12],w1::w0::w5::w7::t14,[w1,w0,w2,w19,w13],[w1,w0,w15,w3,w12,w30],w1::w5::w2::w4::t7,511::w5::w8::t5,[w0,w8,w28,w2,w7,w22]] else [31::w1::517::w0::t25,w1::w5::w2::w4::t17,[w1,w5,w4,w12,w6],w0::w2::w19::w3::t16,w5::w8::w2::w3::t7])))

def b6g7 (i : ℕ) : List (List ℕ) :=
  (if i < 60 then (if i < 58 then (if i < 57 then [[31,w1,w0,w2,w52,w25],[31,w1,w0,w2,w35,27123],[31,w1,w0,w4,w18,w16],[31,w1,w0,w3,w6,32392],[31,w1,w9,w16,w17],[31,511,615,w0,w8,w3],[31,511,w0,w8,w33,w2],w0::w8::w2::w31::t11] else [[31,w1,517,w0,w11,w10],[31,w1,w0,w28,w2,16883],[31,w1,w8,w2,w4,w35],31::w1::w29::t51,[31,w1,w4,w9,w25,w6],[31,511,w0,w2,w57,w3],31::w0::w8::w7::t28,31::w8::w4::w3::t22]) else (if i < 59 then [31::408::511::t42,[31,w1,517,w0,w2,w9],31::w1::999::w0::t25,[31,w1,w0,w2,w13,w63],[31,w1,w0,w15,w13,w16],31::w1::w2::w61::t3,31::3456::w0::w8::t10,[31,w0,w8,w2,w3,32528],31::w0::w8::w7::t14,[31,w0,w42,w2,w7,w3],31::w8::w2::w4::t7,[w1,511,w0,w46,w11,w4],[w0,w44,w2,w4,w14],w5::w8::w2::w3::t23] else [[31,w1,w0,w2,w3,32563],31::w8::w2::w4::t17,[w0,w2,w3,w12,w45,w14]])) else (if i < 62 then (if i < 61 then [31::w1::w0::15564::t7,[31,w1,w8,w28,w2,w24],[31,w1,w4,w12,w26,w16],[31,511,w0,w3,w17,w27],[31,w0,w8,w21,w2,w17],[31,w0,w42,w2,w7,w10],[31,w0,w36,w2,w14],31::w0::w43::w7::t4] else [31::w1::517::w2::t0,[31,w1,999,w0,w2,w9],31::w1::w0::3687::t13,31::615::w3::w26::t8,31::w8::w2::w4::t23,w1::w0::w36::w11::t11]) else (if i < 63 then [31::204::w1::t33,[31,w1,511,w0,w13,27511],31::w1::517::w0::t6,[31,w1,615,w0,w9,w18],[31,w1,w0,w32,w21,w2],[31,w1,w8,w4,w12,w6],[31,w1,w29,w46,w2,w4],[31,w1,w15,w3,w9,w30],31::w1::w55::w9::t27,31::511::w0::6114::t5,[31,511,w0,w2,w13,w38],[31,w0,w8,w21,w2,w38],[31,w0,w8,w2,w52,w3],[31,w8,w4,w10,w6],w1::511::w0::w42::t5,[w1,615,w9,w22],w1::w51::w0::w2::t26,[w1,w0,w11,w7,w23,w12],[w1,w0,w11,w4,w24,w12],[w0,w8,w2,w11,w13]] else [31::340::w1::t0,[31,w1,615,w0,w7,w9],[31,511,w2,w23,w3,w26],31::2310::w0::w2::t26,31::w0::w2::w31::t21,31::w2::w19::t50,[511,w0,w2,w23,18975,w3]])))

def b6g8 (i : ℕ) : List (List ℕ) :=
  (if i < 68 then (if i < 66 then (if i < 65 then [[31,w1,517,w0,w4,w10],31::w1::999::w2::t0,[31,w1,3480,w0,w29,w3],31::w1::w0::3687::t10,[31,w1,w0,w21,7775,w2],[31,w1,w0,w42,7757,w2],31::w1::w0::w43::t13,[31,w1,w0,w4,18975,w3],[31,w1,w33,w2,w26],[31,w1,w2,w13,w18,w26],[31,w1,w15,w3,w18,w25],31::511::w0::w9::t27,[31,w0,w8,w2,w52,w10],31::w0::w36::w34::t13,31::w8::w2::w31::t3,[31,w8,w7,w24,w3],w1::w0::w5::w4::t28,[w1,w5,w11,w24,w3]] else [[31,w1,615,w2,w9,w17],[31,w1,615,w9,w18,w6],31::w1::999::w0::t6,[31,w1,w0,w21,w52,w17],[31,w1,w0,w21,w15,w12],[31,w1,w0,w46,w4,w41],[31,w1,w0,w11,w53,w3],31::w1::w0::w19::t9,[31,w1,w5,w2,w4,w35],[31,w1,w5,w2,w10,w27],[31,w1,w21,7757,w2,w25],[31,w1,w11,w3,w26,w17],[31,511,w0,w15,w10,w9],[31,w0,w8,w11,w20,w10],[31,w0,w40,w2,w9,w14],31::w0::w36::w34::t2,[31,w0,w2,w3,w10,28672],[31,w8,w2,w12,w18,w14],w1::w0::w21::w42::t5]) else (if i < 67 then [31::w1::615::w7::t0,[31,w1,w50,w0,w2,w18],[31,w1,3480,w0,w3],[31,w1,w21,w42,w2,w26],[31,511,w0,w46,w7,w4],31::w47::w0::w29::t2,[31,w0,w2,w20,w13],511::w5::w2::w3::t29,[w0,w5,w2,w7,w13]] else [[31,w1,615,w0,w11,w9],[31,w1,615,w8,w9],31::w1::w47::t6,[31,w1,w0,w11,w25,w17],31::w1::w0::w19::t22,[31,w1,w11,w10,w26,w17],31::511::w2::w4::t21,31::615::w0::3687::t15,[w1,w0,w5,w2,w12,30120],511::w0::w5::w2::t24,615::w0::w3::t52,w0::w5::w2::w31::t4,w5::w2::w11::t50])) else (if i < 70 then (if i < 69 then [[31,w1,w0,w33,w15,w13],[31,w1,w0,w2,w35,26943],[31,w1,w0,w11,16883,w3],[31,w1,w5,w28,w2,w24],31::w1::w4::w15::t30,31::w0::w40::6114::t5,[31,w0,w3,w6,w17,w30],[w1,w0,w5,w33,w2],[w1,w0,w5,w2,w13,w18],w1::w5::w4::t44] else [[31,w1,608,w0,w2,w9],[31,w1,615,w0,w9,w25],[31,w1,w0,w28,w2,w61],[31,w1,w0,w28,w2,28672],[31,w1,w0,w46,w4,w23],[31,w1,w8,w49,w2],[31,w0,w5,w7,w19,w10],[31,w0,w15,w3,w10,w30],w1::w0::w5::w11::t9,[w1,w0,w11,w4,w41,w12]]) else (if i < 71 then [31::w1::615::w11::t0,[31,w1,w51,w2,w10,w9],w5::w8::t5,w5::w2::w4::t16] else [[31,w1,w0,w40,w15,w10],[31,w1,w0,w2,27994],[31,w1,w0,w52,w10,w6],[31,w1,w8,w11,w24,w3],[31,999,w0,w2,w10,w6],31::w0::w29::w21::t2,31::w8::w21::7757::t2,[w1,w0,w5,w28,w2,w31],w1::w0::w5::w11::t22,511::w5::w2::t49])))

def b6g9 (i : ℕ) : List (List ℕ) :=
  (if i < 76 then (if i < 74 then (if i < 73 then [[31,w1,608,w0,w4,w12],[31,w1,615,999,w9],[31,w1,615,w9,w25,w6],[31,w0,w8,w33,w2],[31,w0,w8,w2,w13,w18],31::w0::w32::w2::t8,[31,w0,w43,w7]] else [2::31::w1::w55::t0,31::w1::608::w0::t6,[31,w1,w0,w28,w15,w30],[31,w1,w5,w4,w10,w6],31::w0::w8::w11::t9,[31,w0,w44,w2,w4,w14],[31,w0,w11,w7,w41,w10],[31,w0,w7,w4,w24,w10],31::w8::w21::7757::t10,[w1,511,w9,w18,w6],[w1,w0,w11,w10,w17,w22]]) else (if i < 75 then [31::408::t42,31::w1::w50::t12,[31,w1,w0,w2,26624,w63],[31,w0,w8,w21,w42,w2],[31,w0,w8,w2,w10,29849],[31,w0,w40,w2,w16,w14],[31,w0,w28,w2,w19,w14],w1::w50::w0::w5::t13,[w1,w0,w36,w2,w19,w12]] else [[31,w1,615,w5,w9],[31,w1,w0,w2,w57,w12],[31,w1,w5,w7,w24,w3],[31,w0,w8,w28,w2,w31],31::w0::w8::w11::t22,[31,w0,w43,w2,w20,w3],[31,w0,w2,w57,w10],[w1,511,w5,w28,w2,w4],[w1,w0,w36,w2,w19,w3]])) else (if i < 78 then (if i < 77 then [[31,w1,615,w3,w26,w16],[31,w1,w0,w7,w61,w3],[31,w1,w3,w45,w6,w27],31::w0::w34::t13,[31,w8,w2,w12,w13,w26],31::w8::w7::t51,[w1,w0,w36,w11],w1::w5::w11::t51,w2::w4::w3::w9::t20] else [31::w1::615::w4::t0,[31,w1,639,w0,w7,w3],[31,w1,w51,w0,w21,w2],[31,w1,w51,w0,w54,w3],[31,w1,w0,w2,w3,30637],[31,w1,w5,w49,w2],[31,w0,w43,w2,w20,w10],31::w0::w34::t2,[31,w0,w11,w7,w23,w10],204::w1::511::w0::t25,[511,w5,w8,w15,w3]]) else (if i < 79 then [31::w1::w50::t0,31::w1::3487::t33,[31,w1,w0,w49,w2,w35],[31,w1,w0,w36,w2,22515],31::w1::w0::w54::t4,31::w1::w24::t0,31::511::w0::w23::t1,[31,w0,w28,w2,w45,w14],31::w0::6114::t5,[31,w0,w2,w13,w38],w1::w0::w42::t5,[w1,w0,w11,w7,w3,w18],[w0,w5,w28,w2,w11,w14]] else [31::476::w1::t33,31::w1::511::w60::t3,[31,w1,w51,w0,w54,w10],31::w1::w0::w36::t10,31::w1::w0::w34::t13,[31,w1,w0,w2,w10,30637],[31,w1,w0,w3,29849,w6],[31,w1,w5,w4,w3,30120],[31,w1,w42,w2,w26],[31,511,w0,w7,w3,32392],[31,511,w8,w28,w2,w4],[31,w0,w8,w2,w13,w25],[31,w0,w7,w12,w16,w14],[w1,639,w0,w2,w12,w6],[w1,w5,w2,w4,w61,w3],511::w0::w21::w42::t2,511::w5::w7::t6])))

def b6g10 (i : ℕ) : List (List ℕ) :=
  (if i < 84 then (if i < 82 then (if i < 81 then [[31,w1,w0,8338,w11,w17],31::w1::w0::w39::t2,31::w1::w0::w34::t2,[31,w0,7757,w2,w7,w3],w1::615::w0::w5::t14,511::w0::w11::w3::t22,w0::w5::w8::t35] else [31::204::w1::w29::t2,[31,w1,w0,w15,w3,w63],[31,w1,w2,w4,w10,w18],[31,w1,w2,w23,w12,w26],[31,w2,w23,w10,w26],31::w7::w4::w3::t29,[511,w0,w2,w19,w20,w3],w15::w3::w26::t20]) else (if i < 83 then [22::w1::w5::w2::t29,[31,w1,1092,w2,w31,w13],[31,w1,w50,w5,w2,w9],31::w1::w0::w39::t10,31::w1::w0::13466::t29,[31,w1,w0,w31,w15,w13],31::w1::3670::w2::t29,31::w0::w8::w4::t22,[31,w0,7757,w2,w7,w10]] else [[31,w1,517,w3,w26,w6],[31,w1,w0,w2,w13,w27],31::3456::w0::t39,31::w8::w4::t39,w1::w50::w0::t44])) else (if i < 86 then (if i < 85 then [[31,w1,639,w0,w2,w9],[31,w1,w3,w38,w6,w27],[31,w0,w21,w2,w7,w25],[31,w0,w7,w4,w23,w10],[w1,511,w0,w2,w12,w27],[w1,w0,w29,w2,w19,w12],w1::w0::w29::w2::t14] else [[31,204,511,w0,w7,w3],31::340::w1::w15::t3,31::408::w1::w0::t0,[31,w1,w0,w24,w12,w6],[31,w1,w2,w4,w12,w25],[31,511,w0,w21,w2,w6],[31,511,w0,w15,w3,w38],[31,w0,w37,w7,w4],[35,w1,w0,w3,w6,w22],[w1,w0,w5,w2,w23,w12]]) else (if i < 87 then [31::204::w1::t36,[31,322,w0,w2,w13,w18],[31,w1,615,w32],[31,w1,999,w3,w26,w6],31::w1::w50::w5::t6,31::511::w7::t0,[31,615,w9,w14],31::3578::t33,[31,w0,w21,w2,w20,w3],31::w8::7757::t10,31::w8::w4::t24,[w1,w0,w2,w12,w30,32528],w1::w0::w11::w20::t11] else [[31,w1,615,w3,w26,w17],31::w1::639::w2::t0,[31,w1,w0,w5,w58,w2],[31,w1,w0,w32,w2,w16],[31,w0,w8,w42,w2],[31,w0,w2,w3,w10,32392],[31,w0,w2,w9,w16,w14],w0::w28::w2::w4::t20,w0::w2::w23::t31])))

def b6g11 (i : ℕ) : List (List ℕ) :=
  (if i < 92 then (if i < 90 then (if i < 89 then [[31,35,w1,w0,w35,w6],31::35::w1::3687::t1,31::w1::639::w0::t6,[31,w1,w0,w24,w10,w6],[31,w1,w23,w3,w9,w27],[31,w0,w8,w2,w41,w10],[31,w0,w21,w2,w20,w10]] else [[31,w1,615,w32,w9],31::w1::3578::t33,31::w1::w23::t0,[31,w0,w8,w2,w23,w12],[31,w0,w37,w11,w4],[w1,517,w0,w3,w6,w22],[w1,w0,w44,w11,w4],w1::w5::w2::w4::t26]) else (if i < 91 then [31::340::w1::w29::t2,[31,408,w1,w0,w31,w3],[31,w1,w0,w2,22515],31::w1::4256::t0,31::w1::w7::w19::t3,31::3578::w0::w5::t2,[31,w0,w4,w12,w16,w14],w1::w0::w11::w15::t7,[w1,w5,w36,w2,w4],w0::w8::w11::w7::t11] else [[31,w1,w0,w28,w2,32392],[31,w1,w0,w4,w13,w6],31::517::w0::w8::t1,[31,w0,w2,26653,w18,w14],[31,w0,w4,w3,w16,w14],511::w0::w7::t44])) else (if i < 94 then (if i < 93 then [[31,w1,615,w0,4071,w3],[31,w1,999,w0,3687,w3],[31,w1,w0,w37,w11,w4],31::w1::w0::w31::t12,[31,511,w9,w25,w6],31::w0::w2::w23::t7,[w1,511,w0,w4,w12,w6],[511,w0,w11,w7,w13],w0::w2::w41::t16] else [31::w1::w0::4060::t1,[31,w0,w37,15850,w4],31::w0::w2::w23::t17,[31,w8,w21,w2,w4],31::w8::w2::w4::t26,w1::w5::w2::w4::t18,w0::w11::w7::w3::t7]) else (if i < 95 then [[31,w1,w0,w48,w2,w4],[31,w1,w0,w2,w3,27100],31::w1::w11::w20::t3,31::w0::w2::14056::t16,[31,w0,w2,w13,w18,w14],[w1,w0,w21,7757,w2,w22],[w1,w0,w2,w11,w18,w16],w1::w5::w11::w7::t3,511::w0::w2::w23::t11] else [[31,w1,615,639,w9],31::w1::3162::t32,[31,w1,w0,w41,w10,w6],31::w1::w60::t3,31::615::w0::w8::t9,[31,w0,w21,w7,w52,w3],31::w0::w2::14056::t15,31::w0::w2::w23::t23,[w1,511,w15,w3,w9,w18],[w1,w5,w8,w15,w12],[w0,w8,w29,w2,w11,w10]])))

def b6g12 (i : ℕ) : List (List ℕ) :=
  (if i < 100 then (if i < 98 then (if i < 97 then [[31,w1,517,w0,w56,w6],31::w1::w0::w31::t0,[31,w1,w0,w23,w12,w6],31::517::999::t33,[31,w0,w2,w23,18975,w10],[w0,w5,w29,w2,w7,w12],w0::w11::w7::w3::t23] else [[31,204,w1,w0,w28,w2],31::w1::3162::w0::t10,31::w1::w5::w4::t24,[31,w1,w8,w36,w2,w4],[31,w0,w21,w7,w52,w10],31::w0::w11::w7::t21,31::w0::w7::w19::t4,31::w8::w2::w4::t18,[31,w11,w7,w3,w10,w26],[w1,615,w0,w3,w27,w22],w1::w0::w21::w42::t13,[w1,w5,w7,w4,w12]]) else (if i < 99 then [31::w1::3140::w2::t28,[31,w1,w0,w32,w18,w6],[31,w1,w0,w2,23231,w3],[31,w1,w0,w15,w10,w45],[31,w0,w21,w2,w3,w38],31::w0::w7::w15::t7,31::w0::w9::w18::t8,31::w8::w11::w7::t3,31::w2::w4::w20::t29,w9::t52] else [[31,w1,w5,w21,w2,w25],[31,w1,w4,w12,w9,w16],[31,511,w0,w2,w10,w27],[31,w0,w29,w2,w20,w10],31::w0::w11::w7::t29,[31,w0,w11,w3,w14,w27],[w1,w0,w2,w19,w20,w12]])) else (if i < 102 then (if i < 101 then [[22,w1,w0,w2,w13,w25],31::w1::511::w4::t0,31::w1::615::3687::t12,[31,w1,2052,w2,w18,w16],[31,w1,3076,w2,w12,32735],[31,w1,w0,w33,w15,w12],[31,w1,w0,w44,w7,w4],[31,w1,w0,18711,w15,w18],31::615::999::t42,31::w47::w5::w8::t2,[31,w0,w5,w2,w23,w10],31::w0::w33::6114::t5,[31,w0,w21,w2,w10,w38],31::w0::w2::w24::t16,31::w8::w29::w7::t6,w1::615::639::w0::t14,w1::w0::w29::w11::t1,w1::w0::w33::w42::t5,[511,w5,w8,w2,w20,w3]] else [[31,w1,w0,w33,w15,w3],[31,w1,w0,w28,w7,w19],[31,w1,w28,w11,w7,w26],31::w50::w0::t47,[31,w0,w2,w10,w30,32528],31::w0::w11::w20::t4,31::w0::w7::w15::t23,[31,w8,w7,w4,w12],[w1,511,w0,w11,w24,w3],w1::615::w0::t45,[w1,w28,w15,w26,w22],[511,w0,w7,w41,w3],w0::w5::w11::w7::t4]) else (if i < 103 then [[31,w1,w0,w2,22335],31::511::w2::w23::t3,[31,3456,w0,w7,w3]] else [[31,w1,w0,w32,w11,w6],[31,w1,w0,w49,5855,w2],[31,w1,w0,w49,6126,w2],[31,w1,w0,w15,w12,w38],31::w0::w40::6114::t10,31::w0::w11::t34,[31,w0,w15,w10,w38]])))

def b6g13 (i : ℕ) : List (List ℕ) :=
  (if i < 108 then (if i < 106 then (if i < 105 then [31::320::w1::w55::t0,[31,w1,511,w15,w13,w26],31::w1::615::3687::t0,[31,w1,3076,w2,w18,w16],[31,w1,w5,w21,w2,w4],68::w1::511::w5::t5,[w1,w5,w11,w4,w10]] else [[31,w1,w0,w28,w11,w20],[31,w1,w0,w46,w2,w53],[31,w1,w0,w46,w2,16672],[31,w1,w29,w2,w24,w3],31::w5::w8::w21::t2,[w1,w0,w5,w28,w11,w7]]) else (if i < 107 then [[31,615,w0,w3,w16,w14],31::w0::w8::w37::t19,[w1,511,w0,w11,w4,w13],[w1,w0,w2,w11,w13,w30],511::w0::w11::t39,w0::w40::w2::w11::t16] else [[31,w1,615,w55,w9],[31,511,w0,w4,w10,w6],31::w0::w29::w2::t9,31::w0::w43::w37::t10,[31,w0,w2,w10,w6,w30],31::w5::w8::w21::t10,204::w1::w5::t38,[w0,w8,w3,w6,w17,w22],w0::w40::w2::w11::t15])) else (if i < 110 then (if i < 109 then [31::68::511::w8::t5,[31,w1,w0,w46,w2,16883],[31,w1,w0,w24,w41,w3],31::w0::w29::w7::t1,31::w5::w29::w7::t6,[31,w8,w11,w7,w19,w3],[31,w8,w11,w4,w10],[w1,511,w0,w5,w15,w13],w1::2052::w5::w2::t28,w0::w8::w15::w3::t31,[w0,w11,w7,w13]] else [31::35::w0::t40,[31,w1,639,w3,w26,w6],[31,w1,w8,w2,w18,w16],[31,w1,w2,w24,w12,w9],[31,w1,27928,w9,w18,w6],[31,511,w0,w7,w24,w3],[31,w0,w8,w28,w11,w7],[31,w0,w21,w2,w31,w3],511::w0::w11::t24]) else (if i < 111 then [[31,w1,w0,w36,w4,w16],[31,w1,w0,w2,18711,w18],[31,w1,w29,w2,w4,w13],31::w0::8338::t48,[31,w0,w7,w52,w10],[31,w5,w8,w15,w10],w1::w0::w42::t13,w0::w7::w4::w3::t31] else [31::35::w1::w8::t2,31::204::w8::t38,[31,w1,w5,w32,w6],[31,w1,w8,w46,w2,w24],[31,w1,w8,w2,w35],[31,w0,w29,w2,w10,w38],31::w5::t34])))

def b6g14 (i : ℕ) : List (List ℕ) :=
  (if i < 116 then (if i < 114 then (if i < 113 then [[31,w1,511,615,w0,w9],[31,w1,w0,w40,w4,w16],[31,w1,w0,w44,15519,w4],31::w1::w0::w24::t24,31::w1::4256::w15::t3,[31,511,w0,w8,w15,w13],31::w0::4256::t53,[31,w0,8338,w11,w7,w10],[31,w5,w7,w4,w10],[31,w3,w26,w6,w16,w14],w1::511::2116::w5::t5,w1::511::2143::t41,w1::3076::w5::w2::t28,w1::3103::w0::w2::t28,[511,w5,w8,w2,w3,w38]] else [[31,204,w1,w0,w2,27100],[31,w1,w0,w21,w11,w17],[31,w1,w0,w15,w3,31001],[31,511,w0,w28,w2,w23],31::w0::4256::t47,31::w0::6114::t10,[w1,w0,w2,w19,w12,w27]]) else (if i < 115 then [[31,w1,511,w0,w49,w2],[31,w1,w0,w42,7775,w2],[31,w1,w0,w7,w9,w16],31::w1::w5::w32::t0,[31,511,w0,w7,w4,w13],[31,511,w15,w3,w9,w25],[31,w0,w2,w7,w13,w30],[31,w0,w2,w19,w20,w10],[w1,w0,w5,w44,w2,w19],w1::w5::w11::w4::t14] else [31::w1::511::615::t0,[31,w1,615,w0,3711,w3],[31,w1,639,w0,3687,w3],31::w1::w0::7757::t5,31::w1::w0::w58::t2,[31,w1,w2,w4,w13,w9],[31,w1,w2,w3,w56,w26],[31,w8,w7,w4,w19,w3],[w1,w5,w11,w4,w20,w3]])) else (if i < 118 then (if i < 117 then [31::w1::615::w0::t18,[31,w1,w0,w33,w2,w30],[31,w1,w0,w42,w15,w3],[31,w1,w0,9236,w11,w6],31::511::2116::w8::t5,31::511::2534::t41,[31,w0,w15,w12,w18,w14],w1::w0::w36::w44::t13,[w1,w0,w11,w24,w12],w1::w0::w31::w4::t11,[w0,w5,w3,w6,w16,w14]] else [31::w1::w0::w58::t10,[31,w1,w21,w2,w13,w26],[31,w0,w15,w3,w18,w14],w1::w50::w0::t25,[w1,w0,w2,w3,w35,w22],[w0,w8,w21,w2,w22]]) else (if i < 119 then [[31,w1,w0,w42,w15,w10],[31,w1,w0,w2,w52,w9],[31,w0,w37,w2,w4,w24],[w1,w0,w44,w2,w4,w24]] else [31::35::w1::w5::t2,[31,w1,615,w0,w2,w18],[31,w1,w0,w21,w2,w24],[31,w1,w0,w23,w41,w3],[31,w1,w5,w46,w2,w24],[31,w1,w5,w2,w35],31::w1::w29::w31::t6,[31,w1,27924,w9,w6,w16],w1::w55::t45,[w0,w2,w11,w12,w9,w14]])))

def b6g15 (i : ℕ) : List (List ℕ) :=
  (if i < 124 then (if i < 122 then (if i < 121 then [[31,w1,w0,w21,w4,w17],[31,w1,w0,w46,w2,w61],[31,w1,w0,w36,w2,w24],31::w1::w36::w2::t30,[31,w1,w15,w13,w26],w15::w3::w9::t20] else [[31,w1,w0,10256,w2,16672],[31,w1,w36,w2,w3,w18],[31,615,w0,w3,w14,w27],[31,w15,w3,w12,w26,w14],w1::511::w5::t51,w1::w0::w5::w21::t5,[w1,w0,w2,w3,w56,w22],[w1,w0,w4,w19,w12,w6]]) else (if i < 123 then [[31,w1,w0,w40,w2,w24],31::w1::w11::w19::t0,[31,w1,w3,w26,w6,w30],31::2112::w8::t55,[31,3456,w0,w2,w10,w6],31::w32::t8,[w1,615,w2,w9,w22],[w1,w0,w2,w11,26624,w30],[w1,w0,w11,w4,w13]] else [20::31::w1::w55::t0,31::340::w1::w2::t0,[31,w1,615,w2,w12,w26],[31,1160,w0,w8,w29,w10],[31,w0,w8,w2,w3,w56],511::w0::w29::t48,[511,w5,w8,w2,w31,w3],w0::w11::w4::w3::t16])) else (if i < 126 then (if i < 125 then [31::35::w1::w0::t14,[31,w1,w0,w3,29671,w6],31::w1::w31::w4::t3,31::608::w0::t40,[w1,w0,w5,w15,w13],w0::w29::w2::w7::t11,w0::w32::w2::w3::t20] else [[31,w1,615,w0,w32,w6],31::511::w8::t51,31::615::w0::t34,31::w0::w8::w21::t5,[31,w0,w46,w2,w19,w14],31::w8::w7::w4::t9,31::w32::t34,[31,w28,w15,w26,w14],w0::w5::w15::w3::t16]) else (if i < 127 then [[31,w1,615,w0,w2,w25],[31,w1,615,w2,w10,w26],31::w1::3480::t32,[31,w1,w0,w21,w2,w41],31::3136::w8::t55,31::3554::w0::t55,[31,w0,w2,w20,w10,w38],[w1,511,w5,w46,w2,w4],[w1,w0,w5,w3,w6,w30]] else [[31,w1,615,w8,w2,w9],[31,w1,w0,w7,w24,w12],[31,w1,w21,7757,w2,w9],31::w1::w9::w18::t27,[31,w0,w21,w2,w23],[31,w0,w2,w31,w10,w9],31::w0::w2::w23::t26,[31,w0,w7,w24,w10],[31,w8,w7,w4,w3,w38],w1::615::w0::w5::t13,[w1,w0,w11,w23,w12],w0::w2::w4::w20::t31])))

def b6g16 (i : ℕ) : List (List ℕ) :=
  (if i < 132 then (if i < 130 then (if i < 129 then [31::w1::517::w0::t14,[31,w1,w29,w2,w13,w26],[31,w1,w4,w9,w6,w16],31::w0::w8::w40::t5,[31,w0,w8,w15,w13],[31,w0,w40,7908,w2,w14],[31,w0,w2,w20,w10,w27],511::w0::w11::w7::t3] else [[31,w1,w0,w11,w9,w17],31::w1::w4::w19::t0,31::w1::w4::w20::t0,31::511::w0::7757::t2,31::w8::w7::w4::t12,w1::w5::w36::t46,w1::w5::w11::w4::t12]) else (if i < 131 then [[31,w1,w0,w2,18944,w13],31::w1::w8::w19::t1,[31,511,w8,w46,w2,w4],[31,w0,w8,w3,w6,w30],[31,w0,w2,w7,26624,w30],[31,w0,w7,w4,w13],[w1,w50,w0,w2,w12,w6],[w1,w5,w2,w4,w24,w12],511::w47::w0::w5::t2] else [[31,340,w1,w0,w60,w3],31::w1::615::w8::t6,31::w1::999::w0::t14,[31,w1,w9,w18,w6,w27],31::511::w0::w4::t24,[31,511,w21,w2,w3,w26],[31,511,w2,w4,w10,w9],[31,w0,w2,w4,w53,w10],31::w0::w2::w23::t18,31::w0::w31::t49,31::w11::w4::t50,w0::w29::w2::w11::t4,w0::w28::w15::t20])) else (if i < 134 then (if i < 133 then [[31,w1,511,w0,w48,w2],[31,w1,615,999,w2,w9],31::w1::w11::w9::t27,31::w0::w33::6114::t13,w1::w0::w33::w42::t13] else [[31,w1,w0,w33,w2,32528],[31,w1,w0,w40,w2,w23],[31,w1,w5,w32,w15,w3],[31,w1,w5,w2,w53,w3],31::w0::w33::6114::t2,[31,w5,w8,w2,w19,w10],[31,w5,w8,w2,w20,w10],31::w5::w15::t50,w1::w0::w33::w42::t2,[w0,w3,w6,w14,w27,w22]]) else (if i < 135 then [31::w1::w50::w2::t12,[31,w1,w0,8338,w10,w6],[31,w1,w0,w11,w24,w10],[31,w1,w8,w3,w45,w6],31::w1::w55::t45,31::615::w0::w8::t10,31::1158::w0::t48,[31,w0,w2,w3,w38,w17],[31,w0,w7,w41,w10],[w1,w0,w2,w3,w18,w30],w1::w5::w7::w31::t6,[w0,w2,w11,w3,w45,w14]] else [31::35::w1::t42,31::408::w0::w7::t1,[31,w1,615,w5,w2,w9],[31,w1,w0,w28,w31,w4],[31,w1,w5,w2,w25,w17],31::w0::w33::6114::t10,[31,w0,w7,w3,w38,w6],[w1,w0,w29,w28,w2,w11],511::w0::w5::w21::t2])))

def b6g17 (i : ℕ) : List (List ℕ) :=
  (if i < 140 then (if i < 138 then (if i < 137 then [[31,w0,w2,w10,w38,w17],[31,w0,w4,w20,w10,w6],[31,w40,w2,w26,w14],w0::w2::w4::w19::t16] else [[31,w5,w8,w2,w10,w45],511::w0::w11::w7::t14,[w0,w5,w2,w7,w31,w10]]) else (if i < 139 then [31::w1::w50::w2::t0,[31,w1,w0,w40,w15,w18],[31,w1,w0,7757,w15,w3],31::w1::w5::w20::t1,[31,w1,w3,w26,w16,w17],[31,w1,w9,w25,w6,w27],31::w8::w7::w31::t6,w1::w5::w11::w31::t6,[511,w0,w11,w7,w19,w3],[511,w0,w11,w7,w20,w3],w0::w46::w2::w4::t20] else [31::w1::615::w5::t6,[31,w1,w0,w33,w2,w6],31::w1::w4::w9::t27,31::615::999::w0::t10,31::639::w0::t40,31::w0::w43::w7::t6,w0::w29::t48,[w5,w8,w2,w31,w3]])) else (if i < 142 then (if i < 141 then [[31,w1,615,w0,w9,w16],[31,w1,w0,5644,w2,w4],[31,w1,w0,7757,w15,w10],[31,w1,w5,w4,w18,w6],[31,w1,w8,w2,w61,w3],[31,w1,w21,w15,w3,w26],[w0,w5,w40,w2,w14]] else [[31,w0,10256,w2,w19,w14],[31,w0,w43,w7,w4,w10],[31,w0,w2,w3,w35,w14],31::w5::w8::w2::t9]) else (if i < 143 then [31::w1::w50::w4::t1,[31,w1,w0,w21,w15,w25],[31,w1,w21,w15,w10,w26],[31,w1,w40,w15,w12,w26],[31,w0,w28,w11,w4,w14],[31,w0,w11,w23,w10],31::w5::w8::w7::t1,31::w8::w11::w31::t6,[w1,w0,w5,w3,w16,w17],[w1,w0,3687,w2,w3,w22],[w1,w0,w36,w11,w4,w12]] else [31::w1::517::t41,31::w1::517::w0::t12,[31,w1,615,w9,w6,w16],[31,w1,w0,w49,w2,w19],31::w1::w0::w49::t19,[31,w1,w0,5855,w2,w4],[31,w1,w0,6126,w2,w4],31::w1::3687::t0,[31,w1,w32,w55,w6],[31,w1,w40,w15,w3,w26],[31,w0,w29,w28,w2,w7],31::w0::w21::t48,[31,w0,w7,w3,w38,29849],31::w5::w8::t55,31::w55::t34,w1::w0::w36::w11::t6])))

def b6g18 (i : ℕ) : List (List ℕ) :=
  (if i < 148 then (if i < 146 then (if i < 145 then [[31,w0,w5,w28,w15,w14],[31,w0,w37,w2,w20,w10],31::w32::w15::t15,[w1,615,w3,w26,w22],[w1,w5,w36,w2]] else [[31,w1,w0,w21,w2,w18],31::w1::w11::w31::t0,[31,w51,w0,w2,w7,w10],[31,w0,w21,w11,w7,w10],[31,w5,w8,w2,w10,w38],204::w1::511::w5::t2,[511,w0,w7,w4,w19,w3]]) else (if i < 147 then [[31,w1,615,w32,w2],31::w1::999::w0::t12,31::w1::w32::w55::t0,31::w1::w55::t34,[31,615,w2,w9,w14],31::3578::w0::w2::t1,[31,w0,w8,w3,w16,w17],[31,w0,w21,w2,w7,w9],[31,w0,w36,w34,w2,w4],[w1,w0,w21,w15,w3,w22],[w1,w0,w11,w7,w12,w9],[w0,w8,w2,w3,w12,w30],[w0,w8,w2,w10,w6,w22]] else [31::w1::517::w0::t0,31::w1::w0::7757::t13,[31,w1,w0,w3,29311,w6],31::w51::w8::t2,[31,w0,w2,w31,w3,w38],31::w32::w15::t50,w1::615::639::w0::t13,[w1,w0,w5,w2,w19,w13]])) else (if i < 150 then (if i < 149 then [[31,204,w1,w0,w46,w2],[31,w1,511,w0,w32,w6],[31,w1,w0,w48,w2],[31,w1,w0,w4,w41,w10],[31,w0,w8,w21,w15,w3],w1::w47::w0::w5::t13,w1::w0::w21::w15::t31,511::w0::w11::w7::t9] else [31::204::511::w8::t2,[31,w1,615,w32,w2,w9],[31,w1,w0,w4,w23,w12],[31,w1,w21,w2,w12,w26],31::w51::w8::t10,[31,w0,w4,w23,w10],31::w8::w2::w7::t30,[w1,w5,w2,w3,w30,w63],[511,w0,w11,w4,w20,w3]]) else (if i < 151 then [[2,511,w0,w2,w13,28671],31::w1::608::t42,31::w1::999::w0::t0,[31,w1,w0,w2,w12,28639],31::w1::w0::13470::t29,[31,w1,w5,w3,w38,w6],[31,w0,w8,w21,w15,w10],[31,w0,w8,w2,w13,w16],31::w0::w21::w7::t6,[31,w8,w2,w7,w3,w18],[w1,w5,w2,w3,w9,w30]] else [[31,w1,615,w0,w9,w17],[31,w0,w8,w2,w20,w13],[w1,511,w9,w6,w16],[w1,w0,w5,w2,w13,w45]])))

def b6g19 (i : ℕ) : List (List ℕ) :=
  (if i < 156 then (if i < 154 then (if i < 153 then [31::w1::511::w29::t0,[31,w1,w0,w33,7748,w2],[31,w1,w0,w21,w2,13983],[31,w1,w0,w42,w2,w52],[31,w1,w0,w46,w7,w19],[31,w1,w33,w2,w13,w26],[31,w0,w21,w7,w4,w10],[31,w0,w11,w31,w10,w6],511::w0::w8::w2::t14] else [[31,w1,1092,w2,18944,w3],[31,w1,1160,w0,w3,28672],31::w1::w2::w19::t21,31::615::w0::t53,[31,w0,w2,w3,w25,w30],[31,w8,w2,w3,w30,w63],[31,w2,w3,w10,w26,w30],w1::w0::w5::w21::t13]) else (if i < 155 then [31::w1::608::w0::t12,[31,w1,615,999,w3,w26],[31,w1,615,w50,w0,w3],[31,w1,615,w0,w24,w3],31::w1::615::w9::t27,[31,w1,w0,w42,w2,w6],[31,w8,w2,w3,w9,w30],340::w1::511::w5::t2,w1::511::615::w0::t25,[w1,511,w0,w33,w2,w11],[w1,w0,w5,w29,w15,w12]] else [[31,w1,615,639,w2,w9],[31,w1,w0,w40,w2,w25],31::w1::4847::t0,31::w1::w2::w60::t3,31::w1::w2::w19::t29,31::w0::w2::w18::t8])) else (if i < 158 then (if i < 157 then [[31,w1,511,w0,w2,w35],[31,w1,w0,4256,w2,w16],[31,w1,w0,w46,w11,w20],[31,w0,w43,w2,w4,w20],[31,w0,w2,w3,27504,w14],w1::w0::w5::w33::t5,[w1,w0,w49,w2,w4,w22],[w1,w0,w36,w2,w4,w19],[w1,w0,w2,w11,w3,32528],[w1,w0,w2,w57,w3,w22],[w1,w0,w11,w7,w19,w12]] else [[31,w1,w0,10496,w11,w20],[31,w1,w28,w2,w26,w30],31::511::517::t32,31::w0::w8::w21::t13,[31,w5,w37,w2,w4],[340,w1,w0,w2,w3,w18],[w1,w0,w5,w2,w13,w17],[w1,w5,w44,w2,w4],[w0,w5,w2,w3,w10,w30]]) else (if i < 159 then [31::340::511::w8::t2,31::w1::608::w0::t0,[31,w1,615,w9,w6,w27],[31,w0,w34,w2,w4],w5::w8::w2::w7::t11] else [[31,w1,3480,w0,w5,w3],31::1160::w0::w29::t4])))

def b6g20 (i : ℕ) : List (List ℕ) :=
  (if i < 164 then (if i < 162 then (if i < 161 then [31::w1::w47::t33,31::w1::w47::w5::t6,[31,w1,w0,w29,w3,28056],31::w1::w0::9352::t7,[31,w1,w0,w15,w18,w16],31::w0::w8::w33::t5,[31,w2,w4,w20,w10,w9],w1::511::w0::w19::t1,[w1,w0,w2,w24,w35,w22]] else [[31,w1,615,w0,w41,w3],[31,w1,w0,w39,w2,w4],[31,w1,w0,w34,w2,w4],[31,w1,w5,w21,w2,w9],31::w50::3578::t32,[31,w0,w8,w29,w15,w10],[31,w0,w8,w2,w13,w17],[31,w0,w11,w7,w10,w9],31::w8::w2::w19::t4,[w1,w0,w5,w28,w2,w30]]) else (if i < 163 then [[31,511,615,w0,w7,w3],[31,511,w0,w33,w2,w7]] else [[31,w1,1160,w0,w29,w28],31::w1::w0::w32::t5,[31,w1,w2,w3,w9,32427],31::w1::w55::27935::t0,31::w0::w8::w40::t10,[31,w0,w8,w2,w13,w38],w0::w5::w2::w12::t8])) else (if i < 166 then (if i < 165 then [26::w1::w0::w11::t22,[31,w1,w0,w5,w2,27994],[31,w1,w0,w2,26975,w16],31::w1::w0::13466::t22,[31,w1,w8,w44,w2,w4],[31,w0,w2,w7,w3,32528]] else [31::w1::615::w0::t24,31::w1::639::t42,[31,w1,w0,w36,w12,w6],31::w1::w0::w57::t1,[31,w1,w8,w28,w2,w19],[31,w0,w8,w28,w2,w30],31::w5::w2::w7::t21]) else (if i < 167 then [[31,w1,w4,w18,w16],31::w1::w55::28146::t0,31::w0::3687::t47,[w1,w0,w24,w3,w6,w22]] else [31::w1::w50::w5::t12,[31,w1,w4,w12,w18,w6],[31,511,w0,w2,w53,w3],[31,w0,w21,w2,w4,w20],31::w5::w2::w7::t29,[31,w5,w2,w3,w14,w27],[w1,w0,w11,w4,w20,w12]])))

def b6g21 (i : ℕ) : List (List ℕ) :=
  (if i < 172 then (if i < 170 then (if i < 169 then [31::384::w1::w55::t0,[31,w1,w0,10256,w7,w19],[31,w1,w0,w2,w13,28672],[31,w1,w0,w7,w3,w35],31::w1::w29::t0,[31,511,w7,w3,w26,w6],[31,615,w3,w26,w14],511::w0::w8::w11::t1] else [31::w1::639::w0::t12,[31,w1,w0,w24,w35,w6],31::w5::w2::w20::t4,[31,w8,w7,w19,w3],[w1,511,w5,w2,w24,w3],[w1,w5,w11,w20,w3]]) else (if i < 171 then [[31,w0,w28,w2,w7,w38],[31,w0,w11,w7,w10,w16],340::w1::w5::t2,[w1,w0,w33,w2,w11],[w1,w0,w2,w11,w13,w18],[w0,w8,w2,w23,w3,w22]] else [31::35::w1::w0::t13,31::w1::w50::w5::t0,[31,w1,w23,w3,w26,w6],[31,w0,8338,w7,w3],[31,w0,w11,w7,w19,w10],[31,w0,w11,w7,w20,w10],31::w5::w2::t34,511::w0::w5::w2::t9])) else (if i < 174 then (if i < 173 then [[31,w1,511,w0,13516,w13],[31,w1,615,w0,w21,w2],[31,w1,615,w9,w18],[31,w1,w0,w11,w3,w35],[31,w1,w0,w15,w13,w30],31::511::w0::w20::t1,31::w0::w40::w15::t16,[31,w0,w37,w2,w24],[31,w0,w3,w16,w14,w27],[w1,w0,w44,w2,w24],511::w0::w5::w7::t1] else [[31,w1,615,w7,w9],31::w1::639::w0::t0,31::w1::w5::w28::t19,[31,511,w8,w2,w24,w3],31::w0::w40::w15::t15,[31,w0,8338,w7,w10],340::w1::w5::t36,[w1,w0,w5,w15,w12,w45],w1::w0::w29::t44,w5::w8::t48]) else (if i < 175 then [31::35::w1::w0::t10,31::340::w8::t2,31::w1::3140::t35,[31,w1,w0,w21,w2,16077],[31,w1,w0,7757,w2,w52],[31,w1,w0,w2,w3,32359],[31,w1,w11,w4,w9,w16],31::511::w9::t27,[31,w0,w8,w2,w31,w13],[w1,511,w5,w2,w4,w13],w1::w0::w2::w19::t7,w1::w5::w4::t28,615::w0::w3::t20] else [31::w1::517::w0::t13,[31,w1,615,w0,w40,w2],[31,w1,w0,w37,w2,w24],[31,w1,w0,w2,w4,27100],31::w5::w4::t40,w1::w0::w2::w19::t17,w1::w5::w4::t14,511::w5::w8::t43])))

def b6g22 (i : ℕ) : List (List ℕ) :=
  (if i < 180 then (if i < 178 then (if i < 177 then [31::340::w0::w2::t21,31::w1::1024::w4::t7,[31,w1,2116,w2,w12,28671],31::w1::3076::w4::t28,[31,w1,w0,w32,w6,w16],[31,w1,w0,7757,w2,w6],31::w1::w0::9236::t12,[31,w1,w0,w11,w3,w56],31::w1::w0::15500::t28,31::2534::w0::w2::t28,[31,w0,w9,w6,w16,w14],511::w5::w8::t1] else [31::340::w8::t36,[31,w1,615,639,w3,w26],[31,w1,615,w11,w9],[31,w1,w0,w2,w25,w16],[31,w5,w8,w28,w2,w7],w1::w0::w2::w19::t23,[w1,w0,w23,w3,w6,w22],511::w51::t32]) else (if i < 179 then [31::w1::999::w0::t13,[31,w1,w8,w2,w9,w16],[31,511,w8,w2,w4,w13],31::999::w0::t10,[31,w0,w33,w2,w7],[31,w0,w2,w7,w13,w18],[31,w0,w7,w4,w19,w10]] else [31::408::w1::511::t0,[31,w1,615,w9,w25],31::511::w0::w32::t10,31::3578::w0::w5::t1,31::w0::w8::w23::t1,[511,w0,w3,w6,w16,w17]])) else (if i < 182 then (if i < 181 then [[31,w1,511,w0,15564,w13],[31,w1,615,w0,w7,w12],[31,w1,w0,w33,w2,w18],31::w1::w0::9236::t0,[31,w1,w0,w2,w12,28159],[31,w1,w0,w2,w13,27935],[31,w1,w0,w3,w6,w63],31::1506::t56,31::3558::w0::w2::t28,[31,w0,w21,w42,w2,w7],[31,w0,w49,w2,w4,w14],31::w0::w36::t53,31::w0::w2::20324::t15,w1::1055::t56,[511,w0,w2,w7,w3,w18],w3::w26::t52] else [[31,w1,511,w9,w6,w27],[31,w1,w0,w2,w18,w17],31::w1::w8::w4::t28,31::w0::w36::t47,[31,w0,w11,w7,w3,w38],[31,w37,12262,w2,w4],[w1,w0,w5,w2,w10,w16],[w1,w0,w11,w4,w12,w27],w0::w2::w20::t31,w0::w2::w24::w3::t20]) else (if i < 183 then [[31,w1,w0,w2,w10,32254],[31,w1,w0,w2,27126,w17],31::w1::w0::13452::t22,[31,w1,w0,w7,w18,w6],31::w1::w8::w4::t14,31::486::w0::t55,[31,w0,w11,w4,w20,w10],[31,w2,w4,w12,w18,w14],[31,w2,w41,w3,w26,w14],w1::w0::w29::w15::t11,w0::w8::w2::w11::t7,[w8,w7,w4,w3,w22]] else [[31,w1,w0,w4,w3,w56],31::w1::w19::t0,31::w1::w20::t0,31::1506::w0::t54,31::w8::w7::t12,[31,w2,w4,w3,w18,w14],w1::511::w5::w31::t6,[w1,w0,w2,w19,16672,w12],w1::w5::w11::t12,w0::w8::w2::w11::t17])))

def b6g23 (i : ℕ) : List (List ℕ) :=
  (if i < 188 then (if i < 186 then (if i < 185 then [[31,w1,615,w4,w9],31::w1::w47::t36,31::w1::3162::t33,[31,w1,w0,w23,w56,w6],[31,w1,w33,w2,w12,w26],[31,511,w0,w3,w38,w6],[31,w0,w8,w21,w2,w52],[31,w0,w2,w24,w35,w14],w1::2052::w5::t35,[w1,w0,w15,w3,w38,w22],[w1,w5,w2,w24,w12]] else [[31,w1,w0,w32,w15,w12],[31,w1,w0,w2,w19,w35],[31,w1,w0,w2,w20,w35],[31,w1,w0,w2,w53,w12],[31,w1,w33,w2,w3,w26],[31,w0,w8,w2,w10,w16],[31,w0,w2,w53,w10],[31,w0,w15,w12,w9,w14],w0::w8::w2::w11::t23]) else (if i < 187 then [[31,w1,w0,w46,w31,w4],[31,w1,w0,w3,28696,w6],[31,w1,w0,w9,w6,w30],[31,w0,w8,w21,w2,w6],[31,w0,w43,w37,w2,w4],31::w0::w2::w20::t7,[31,w8,w7,w3,w9,w27],w1::639::w0::t13,[w1,w5,w11,w3,w9,w27],[511,w0,w2,w3,w18,w25],w0::w5::w2::w7::t7,w0::w5::w2::w41::t15] else [31::w1::511::4060::t1,[31,w1,615,w0,w11,w10],[31,w1,w0,w21,w43,w2],[31,w1,w0,w44,w2,w24],[31,w1,w9,w45,w6],31::511::w8::w31::t6,31::615::w0::w5::t15,31::2112::w8::t54,[31,3456,w0,w8,w7,w3],31::w0::w2::w20::t17,[31,w8,w2,w23,w57,w3],w0::w5::w2::w7::t17])) else (if i < 190 then (if i < 189 then [[31,w1,w0,w2,16672,w10],[31,w1,w0,w2,16883,w12],[31,w1,w0,w15,26624,w30],[31,w1,w0,w18,w25,w6],[31,w0,w8,w15,w10,w38],w1::w0::w5::w33::t13,511::w0::w2::w20::t11] else [31::w1::w0::11990::t2,[31,w1,w8,w9,w18,w6],[31,w1,w36,w2,w12,w9],31::w1::w2::w57::t3,31::w0::w2::w20::t23,w1::w0::w5::w33::t2,[w1,w0,w5,w2,w12,w17],w0::w5::w2::w7::t23]) else (if i < 191 then [31::w1::511::w31::t0,[31,w1,w0,w2,w13,32392],[31,w1,w0,w20,w12,w6],31::w1::w8::w11::t12,31::w1::w29::w15::t3,31::w50::w0::t40,31::3456::t42,31::w0::w24::t40,31::w8::w4::t9,w1::w50::w0::t14,[w1,w0,w5,w7,w12,w6],[w1,w0,w11,w31,w4,w12],[w1,w5,w2,w4,w13],w0::w2::w19::t16,w5::w8::t35] else [24::31::w1::w55::t0,[31,w1,615,w0,w4,w12],[31,w1,w0,w21,w52,w6],31::w1::w0::11990::t10,[31,w1,w0,w15,w3,28672],[31,w1,w8,w2,w24,w12],511::w0::w2::w11::t21,511::w0::w2::w19::t4,w5::w8::t43,w5::w2::w4::w3::t16])))

def b6g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then (if i < 194 then (if i < 193 then [[31,w1,w0,w33,w2,w4],[31,w1,w0,w2,w3,27994],31::w0::w8::w33::t13,[31,w0,w7,w4,w10,w27],31::w8::w4::t22,w1::w0::w11::w15::t30] else [[31,w1,w0,3687,w7,w3],[31,w1,w0,w11,w25,w6],[31,w1,w0,w19,w10,w6],[31,w1,w2,w24,w35,w9],[31,w1,w11,w10,w26,w6],31::w0::w8::w33::t2,[31,w0,w8,w2,w12,w17],[31,w0,w42,w2,w7],[31,w0,w46,w11,w4,w14],[31,w0,w43,w7,w3],w5::w8::t54]) else (if i < 195 then [[31,w1,615,w0,w4,w10],[31,w1,w0,5839,w2,w19],[31,w1,w0,w59,w2,w4],31::w1::w5::w7::t12,31::w1::w8::w11::t0,[31,511,w0,w37,w2,w4],[31,w0,w8,w7,w12,w6],[31,w8,w2,w4,w13],[w1,511,w0,w44,w2,w4],[w0,w2,w12,w45,w14]] else [31::408::w1::t0,[31,w1,w47,w0,w28,w2],[31,w1,w9,w38,w6],[31,511,w0,w21,w2,w9],31::w0::w8::w33::t10,[31,w0,w43,w7,w10],[w1,511,w0,w28,w2,w19],[511,w0,w2,w3,w10,w45]])) else (if i < 198 then (if i < 197 then [31::204::w1::t41,[31,w1,w0,w58,w2,w4],[31,511,w8,w2,w13,w26],31::511::w2::w20::t3,31::w0::w29::t39,31::w0::w2::w57::t4,[w1,w0,w36,w11,w12],[w1,w0,w2,w3,w12,w63],w1::w4::t45,511::w5::w2::w7::t3] else [31::w1::w0::3687::t25,[31,w1,w5,w2,w9,w17],31::w0::w29::w15::t4,31::w0::w34::t46,31::w0::w41::t40,[w1,w0,w5,w11,w10,w6],w1::w0::w36::t25]) else (if i < 199 then [[31,w1,w0,w12,w13,27511],31::w1::w5::w7::t0,[31,w47,w8,w2,w7,w3],31::w0::6114::t35,[31,w0,w2,w20,w53,w10],[31,w0,w2,w12,w13,w38],w1::w0::w42::t35,[w1,w0,w36,w44,w2,w4],[w1,w0,w2,w4,w35,w22],511::w0::w7::t14] else [31::340::w1::w32::t2,[31,w1,w0,w2,w35,w27],[31,w1,w0,w2,w13,32528],[31,w1,w0,w2,w56,w17],[31,w1,w0,w2,w18,31152],31::w1::w0::13483::t12,[31,w1,w0,w31,w3,32392],31::w1::w0::w52::t9,[31,w1,w0,w19,w3,30120],31::w1::3687::w2::t12,[31,w1,w29,w2,w3,w63],31::w1::7757::w2::t21,[31,w1,w2,w19,20324,w3],31::999::w0::w2::t9,[31,w0,w29,w2,w3,29154],31::w0::w21::w2::t18,31::w0::6114::t43,[31,w0,w2,w20,16883,w3],[31,w0,w2,w3,w13,w38],w1::639::w0::w2::t14,[w1,w0,w29,w2,w3,28703],w1::w0::w42::t43,[w1,w0,w2,w19,w61,w3],w1::w5::w31::t6,[511,w0,w7,w19,w3],511::w5::w2::t21,[511,w11,w7,w3,w26]])))

def b6g25 (i : ℕ) : List (List ℕ) :=
  (if i < 204 then (if i < 202 then (if i < 201 then [31::35::w1::w8::t1,[31,w1,w0,w28,w2,w57],[31,w1,w42,w2,w3,w26],31::999::w0::w7::t1,[31,w0,w36,w34,w2],[31,w0,w15,w3,w45,w14],[w1,511,w0,w2,w12,32528],511::w0::w5::w8::t5] else [[31,w1,w51,w0,w15,w3],[31,w1,w0,w29,w28,w15],[31,w1,w0,w21,w40,w2],31::w1::w0::w52::t22,31::w1::w5::w4::t9,31::w1::7757::w2::t29,31::999::w0::t55,[31,w0,w8,w11,w10,w6],31::w0::6114::t54,[31,w0,w2,w10,w13,w38],[31,w0,w7,w31,w4,w10],w1::w0::w42::t54,[w1,w0,w28,w2,w24,w22]]) else (if i < 203 then [[31,w1,w0,w42,w2,13983],[31,w1,w0,w42,w2,w25],[31,w1,w0,w40,w36,w2],[31,w1,w0,w9,w16,w17],[31,w1,w42,w2,w10,w26],[31,w1,w36,w2,w4,w18],[31,w0,w21,7757,w2,w7],31::w0::w2::w23::t21,[31,w2,w23,w3,w10,w26],[w1,w0,w2,w12,w9,w30],[511,w5,w2,w3,w9,w25]] else [[31,w1,w51,w0,w15,w10],[31,w1,w0,w36,w34,w2],[31,w1,w0,w2,w52,w13],[31,w1,w0,w2,w53,26897],[31,w1,w0,w2,w61,w10],31::w1::w0::13483::t0,31::w1::w5::w4::t22,31::w1::3687::w2::t0,31::w1::4060::t1,[31,w0,w8,w7,w3,29849],[31,w8,w2,w7,w57,w3],31::w8::w2::w23::t3,31::w8::w31::t6,[w1,w0,w5,w11,w3,30120],[511,w0,w8,w28,w2,w11],[511,w0,w11,w20,w3]])) else (if i < 206 then (if i < 205 then [31::w1::639::w0::t10,31::w1::1092::w31::t1,[31,w1,w0,w21,w15,w9],31::w1::w0::w24::t28,[31,w1,w5,w9,w25,w6],[31,w1,w44,11871,w2,w4],[31,w1,w2,w3,w9,w63],31::w0::w2::w23::t29,[w1,615,w2,w3,w26,w22]] else [[31,204,w1,w0,w31,w3],31::340::w1::t41,31::w1::w0::w24::t14,[31,w1,w9,w6,w16,w17]]) else (if i < 207 then [[31,w1,w50,w0,w19,w3],[31,w1,w0,8338,w11,w6],[31,w1,w0,w2,26624,32392],[31,w1,w0,w15,w3,28703],[31,w1,w28,w2,w23,w26],31::w1::w31::t0,31::w51::w0::w29::t2,[31,w8,w21,7757,w2],340::w1::511::w0::t13,[511,w5,w2,w7,w20,w3],w5::w11::w4::t15] else [[31,w1,w0,w42,w2,w4],[31,w1,w0,w49,w7,w4],[31,w1,w0,w40,w15,w9],[31,w1,w0,w4,w35,w6],31::w1::3687::w4::t1,31::w1::w8::w15::t30,31::511::w0::w28::t19,31::615::639::w0::t15,[31,w0,w8,w2,w10,31001],31::w8::7757::t37,[w1,w0,w5,w2,w12,31152],w1::w5::w8::t44,[511,w0,w5,w28,w2,w7]])))

def b6g26 (i : ℕ) : List (List ℕ) :=
  (if i < 212 then (if i < 210 then (if i < 209 then [31::35::w1::w5::t1,[31,w1,w8,w15,w3,w18],[31,w1,w32,w18,w6],[31,w1,w21,w2,w4,w25],31::w0::w8::w42::t2,31::w9::w18::t8,[w1,511,w0,w2,w9,w16],[w1,615,w0,w9,w22],w0::w2::w23::w3::t31] else [31::340::w1::w0::t0,[31,w1,w15,w3,w9,w45],[31,w1,w9,w6,w16,w27],[31,w0,w7,w41,19426,w3],[w1,w0,w2,w11,w12,w25],w1::w0::w2::w19::t26]) else (if i < 211 then [[31,w1,w0,w2,22515,w12],[31,w1,w0,w4,w13,w16],[31,w1,w7,w4,w3,w18],31::w0::w8::w42::t10,31::w0::w43::t19,31::w0::w7::w15::t29,[31,w5,w28,w2,w4,w14],[w1,511,w0,w11,w15,w13],w1::w50::w0::w5::t25,[w1,w0,w49,w2,w22],[w1,w0,w36,w2,w19],[w1,w5,w36,w2,w4,w12]] else [[31,w1,615,3687,w9],[31,w1,w0,w49,w11,w4],[31,w1,w0,w2,22515,w3],[31,w1,w0,w11,w57,w3],[31,w1,w0,w7,w24,w35],[31,w1,w0,w54,w3],[31,w1,w32,w9,w18,w6],31::w0::w40::w2::t8,[31,w0,w2,w3,w10,w63],w1::615::t45,w1::w5::w36::t38,[511,w5,w8,w28,w2]])) else (if i < 214 then (if i < 213 then [31::w1::615::w8::t12,[31,511,w0,w2,w23,w13],[31,w0,w34,w2],w1::511::w0::w4::t14,[w1,w0,w28,w2,w23,w22]] else [[31,w1,511,w0,w2,27100],[31,w1,w0,w43,w2,w19],[31,w1,w0,w54,w10],[31,w1,w0,w20,w41,w3],[31,w0,w2,w7,w10,w18],31::w11::t34,w1::w0::w2::w19::t18,511::w0::w11::w7::t17,511::w0::w11::t9,511::w5::w8::w2::t18,w0::w2::w41::w3::t16]) else (if i < 215 then [[31,w0,w8,w28,w2,w23],31::w8::w21::t38,31::w2::w24::t50,31::w7::w4::t21] else [31::w1::3480::t33,[31,w1,w0,w28,w2,w63],[31,w1,w0,w39,w2],[31,w1,w0,w34,w2],[31,w1,w0,w11,w24,w35],[31,w1,w0,w11,27504,w6],31::w1::w0::w23::t28,[31,w1,w5,w2,w9,31152],[31,511,w0,w2,w10,32528],[31,w0,w2,w23,w10,w56],w1::639::w0::w11::t1,511::w0::w42::t37,w28::w2::w26::t20])))

def b6g27 (i : ℕ) : List (List ℕ) :=
  (if i < 220 then (if i < 218 then (if i < 217 then [31::w1::615::w8::t0,31::w1::w0::w24::t9,31::w1::w0::w23::t14,[31,w1,w8,w46,w2,w19],[31,w8,w21,w2,w4,w10],31::w7::w4::t29,w1::w5::w8::w15::t11] else [[31,w1,w0,w2,w3,31669],31::w1::w0::w19::t24,[31,w1,w2,w19,w10,w9],[31,w1,w11,w23,w3,w26],[31,w1,w15,w3,w9,w38],[31,511,w0,w2,w52,w3],[31,w0,w8,w7,w41,w3],[31,w0,w2,w7,w12,w25],[31,w0,w2,w10,w9,w30],[w1,w0,w11,w23,18975,w3],[511,w5,w2,w4,w20,w3],w0::w8::w2::w11::t26]) else (if i < 219 then [[31,w1,615,999,w0,w9],[31,511,w0,w7,w15,w13],[31,w8,w2,w7,w12,w9],w1::w5::w7::w4::t11] else [[31,511,w0,w28,w2,w38],[31,w0,w2,w12,w14,w27],[w1,511,w0,w9,w18,w6]])) else (if i < 222 then (if i < 221 then [[31,w1,511,w0,w33,w15],31::w1::615::w5::t12,[31,w1,w0,w28,w15,w45],[31,w1,w0,w2,16659,w12],[31,w1,w0,w2,w24,w13],[31,w1,w32,w4,w6],[31,w1,w9,w6,w17,w27],[31,w0,w40,w2,14056,w14],31::w4::t34,w1::511::w0::w11::t12,w1::1092::w2::w31::t11,[w1,w0,w29,w2,w12,w6]] else [31::340::511::w0::t10,31::w1::615::999::t0,[31,w1,w0,w2,w3,31609],31::w1::w11::w4::t21,31::w0::w21::t19,31::w0::w2::w20::t26,[31,w0,w7,w3,w30,32392],31::w2::w41::t50,w1::w0::w5::w11::t24,[w1,w0,w11,w20,w12],w0::w5::w2::w7::t26,w0::w8::w2::w11::t18]) else (if i < 223 then [[31,w1,511,615,w9],[31,w1,511,w0,w60,w3],[31,w1,w0,w15,w3,32528],[31,w0,w2,w4,w35,w14],31::w8::w7::w4::t11] else [31::408::w0::t39,31::w1::w50::t51,[31,w1,w0,w21,w2,w16],[31,w1,w0,w2,22335,w3],31::w1::w0::w41::t9,31::w1::w5::w15::t21,31::w1::w32::w4::t0,31::w1::w11::w4::t29,[31,w0,w37,w2,w4,w19],[31,w0,w37,w2,w4,w20],31::w0::w3::w38::t27,[w1,w0,w21,w2,w11,w13],[w1,w0,w44,w2,w4,w19]])))

def b6g28 (i : ℕ) : List (List ℕ) :=
  (if i < 228 then (if i < 226 then (if i < 225 then [31::w1::615::w5::t0,[31,w1,w0,w21,w2,w19],31::w1::w29::w2::t12,[31,w0,w15,w3,w10,w38],w1::511::w0::w11::t0,w0::w8::w29::t48] else [31::w1::w0::w36::t19,[31,w1,w0,w2,w4,22496],[31,w1,w0,w2,22335,w10],31::w1::w0::w41::t22,31::w1::w5::w15::t29,31::w0::w8::w11::t24,[31,w0,w28,w2,w24,w14],31::w0::w2::w20::t18,[31,w0,w7,w24,16883,w3],[340,w1,w0,w2,w12,w9],w1::w5::w11::t49,w0::w5::w2::w7::t18,[w0,w8,w11,w7,w12],w5::w8::w2::t26]) else (if i < 227 then [[31,408,511,w0,w7,w3],[31,w1,w2,w4,w18,w16],[31,w8,w28,w7,w4],[w1,w5,w28,w11,w4]] else [31::w1::w0::w41::t12,[31,w1,w2,18944,20036,w3],31::w0::w4::w12::t8,[31,w8,w29,w2,w4,w10],[204,w1,w0,w2,w19,w3],w1::511::615::w0::t14])) else (if i < 230 then (if i < 229 then [[31,340,w1,w0,w15,w3],[31,w1,w0,w21,w2,w45],[31,w1,w0,w28,w15,w38],31::w1::w29::w2::t0,31::511::w0::w7::t12,[31,615,w2,w3,w26,w14],[31,w0,w29,w7,w19,w3],[31,w0,w2,w23,w13],[w1,w0,w5,w21,w2,w11],[w1,w0,7757,w2,w3,w22],[511,w47,w0,w2,w7,w3],w0::w11::w7::t7] else [[31,w1,w0,w2,27100],[31,w1,w0,w31,w24,w3],[31,w1,w55,w9,w18,w6],[31,w5,w2,w7,w10,w9],31::w8::w11::t49,[w1,w0,w11,w24,w61,w3],w0::w11::w7::t17,w5::w8::w2::t18]) else (if i < 231 then [[31,w1,w32,w15,w3,w18],[31,w0,w21,w7,w52],31::w5::w8::t39,[31,w15,w3,w9,w18,w14],w1::w0::7757::w2::t31,[w1,w0,w4,w23,w3,w22]] else [31::w1::w0::w23::t12,31::w1::w0::w41::t0,[31,w1,w2,w4,w35,w9],[31,511,w0,w2,w9,w17],[31,w0,w8,w40,w2,w7],[31,w0,w21,w2,w7,w13],31::w0::w7::w52::t4,31::w5::w8::w15::t4,[w1,w0,3687,w3,w6,w22],w0::w11::w7::t23])))

def b6g29 (i : ℕ) : List (List ℕ) :=
  (if i < 236 then (if i < 234 then (if i < 233 then [[31,w1,615,1023,w0,w3],[31,w1,615,w0,w32],[31,w1,615,w2,w9,w18],[31,w1,639,999,w0,w3],31::w1::w0::4256::t5,[31,w1,w0,w2,w61,26943],[31,w1,w8,10256,w2,w19],[31,w1,w8,w2,w3,w35],31::w1::w29::w4::t1,31::511::w0::w7::t0,[31,615,w0,w9,w14],[31,w0,w8,w21,w2,w11],[31,w0,w28,w2,w41,w14],[31,w0,w7,w19,w10],[31,w11,w7,w10,w26],w1::511::w5::t0,[w1,w0,w21,w2,w25,w22],w0::w5::w29::t48] else [[31,w1,w8,w28,w11,w4],[31,w0,w21,w2,w38],31::w0::6114::w2::t26,[31,w0,w2,w12,w10,w38],[31,w0,w11,w7,19426,w3],[31,w5,w8,w2,w3,29154],31::w5::w7::t49,w1::w0::w42::w2::t26,[w1,w0,w11,w7,18975,w3]]) else (if i < 235 then [[31,w1,w51,w5,w2,w25],[31,w1,w0,w31,w4,w13],[31,w0,w49,w2,w14],[31,w0,w37,w59,w2,w4],[31,w0,w2,w4,22045],[w1,w0,w29,w2,w11,w13],615::w0::w2::w3::t20] else [[31,w1,615,w0,w32,w9],[31,w1,615,w32,w6],[31,w1,w0,w2,w52,w12],31::w1::w0::w23::t0,[31,w1,w5,w8,w28,w15],[31,w1,w4,w9,w16],31::511::w0::w4::t9,31::615::t34,31::1092::w2::w31::t4,[31,w0,w29,w2,w10,w6],[31,w0,w2,w3,w17,w30]])) else (if i < 238 then (if i < 237 then [31::w1::w0::4256::t0,[31,w1,w0,w33,w15],31::w1::w0::w48::t5,[31,w1,w0,w15,w13,w18],[31,w1,w2,w31,w3,27988],[31,w1,w55,w9,w25,w6],31::511::w8::t0,[31,w0,w5,w21,w2,w7],[31,w0,w11,w20,w10],31::w0::w11::w24::t15,[31,w0,w7,w3,w6,w30],511::w5::w8::w2::t1,[w0,w5,w11,w7,w10]] else [[31,w1,w0,w2,w4,22045],[31,w1,w0,18944,w3,32392],[31,w1,w5,w28,w7,w4],[31,w1,w2,18944,w3,w26],[31,w0,w2,18944,19426,w3],[31,w0,w2,w3,w38,w30],[w1,w0,w21,w2,w4,w22],[w1,w0,w2,18944,18975,w3],w1::w0::w11::w24::t11,511::w0::w21::w2::t25]) else (if i < 239 then [31::w1::615::w32::t0,[31,w1,w0,w21,w42,w15],[31,w1,w0,w21,w2,w27],[31,w1,w0,w60,w3],[31,511,w0,w9,w25,w6],[w1,511,w0,w15,w3,w18],511::w11::w7::t3,[w0,w8,w21,w2,w3,w22]] else [[31,204,w0,w2,w20,w3],[31,w1,615,w2,w9,w25],[31,w1,1092,w28,w2,w31],[31,w1,w0,w21,w11,w6],[31,w1,w0,w36,w2,w27],31::511::w0::4105::t2,[31,w5,w2,w7,w20,w10],[w1,w0,w2,w11,w13,w9]])))

def b6g30 (i : ℕ) : List (List ℕ) :=
  (if i < 244 then (if i < 242 then (if i < 241 then [[31,340,w0,w2,w10,w9],[31,w1,2116,w2,w13,w18],[31,w1,w5,w2,w3,w35],[31,w1,w15,w12,w13,w26],31::w51::w5::w8::t2,[31,w0,w43,w37,w2],[31,w5,w8,w21,w2],w1::w0::w4::w19::t28,w0::w8::w21::w2::t31] else [[31,w1,615,639,w0,w9],[31,w1,w0,w40,w2,w27],31::w1::w0::w60::t3,[31,w1,w15,w3,w13,w26],[w1,w0,w5,w2,18944,w3],511::w0::w8::t44]) else (if i < 243 then [[31,408,w0,w7,w3],31::w51::w5::w8::t10,[31,w0,w29,w2,w7,w13],[31,w8,w2,w4,w19,w10],[w1,511,w15,w3,w12,w26],w1::w0::w11::w4::t7,[w0,w40,w2,w11,w14]] else [[31,w1,w0,w2,26653,w18],w1::w0::w11::w4::t17,w0::w8::w15::t31])) else (if i < 246 then (if i < 245 then [31::340::w1::w60::t3,31::w1::615::639::t0,[31,w1,615,w0,w29,w3],[31,w1,w0,w29,w33,w2],[31,w1,w2,w18,w26,w16],w1::w0::w5::w15::t7,w0::w9::t52] else [31::w1::3487::t32,[31,w1,w0,w4,w10,w16],31::w1::w11::w24::t3,[31,w0,w8,w2,18944,w3],w1::w0::w5::w15::t17,w1::w0::w11::w4::t23,w0::w7::w4::t31]) else (if i < 247 then [31::450::w0::w2::t30,31::476::w1::t32,[31,w1,w0,w21,w4,w6],[31,w1,w0,w7,w12,w27],[31,w1,w4,w9,w17],31::511::517::t33,[w1,511,w0,w46,w2,w19]] else [[31,w1,w0,w36,w4,w6],[31,w1,w4,w23,w57,w3],[31,w0,w2,w7,w13,w9],w1::w0::w5::w15::t23])))

def b6g31 (i : ℕ) : List (List ℕ) :=
  (if i < 252 then (if i < 250 then (if i < 249 then [[31,w1,511,1160,w0,w13],31::w0::w8::w15::t7,31::w0::w21::w2::t24,31::w0::w7::w24::t4,w1::2116::w5::t35,w1::2143::t56,[w1,w0,w5,w2,w18,w16],w1::w0::w11::w23::t11] else [31::w1::w50::t6,[31,w1,w0,w33,w2,w9],[31,w1,w0,w40,w4,w6],[31,w1,w0,w7,w4,w35],31::2310::w0::w8::t5,31::w0::w8::w15::t17,[w1,w5,w2,w4,w12,w27],[511,w0,w28,w11,w7]]) else (if i < 251 then [[31,w1,517,w2,w3,w26],[31,w1,615,w9,w16],[31,w1,w0,w58,w2],31::511::615::t42,31::w50::3578::t33,31::3456::w0::w2::t9,[31,w0,w21,w2,w23,w10],[31,w0,w2,w23,w57,w10],31::w0::w7::w4::t7,31::w0::w4::w41::t15,[31,w5,w2,w4,w20,w10],w1::w50::w0::w2::t14,[w1,w0,w2,w19,w24,w12],511::w0::w8::w15::t11,[511,w0,w2,w10,w9,w18]] else [[31,w1,w0,w42,w15],[31,w1,w0,w2,24309,w12],[31,w1,w4,w3,w45,w6],31::3456::w0::w7::t1,31::w0::w8::w15::t23,31::w0::w7::w4::t17,[31,w2,w4,w12,w9,w14],[340,w1,511,w2,w3,w18],511::w0::w11::w7::t18])) else (if i < 254 then (if i < 253 then [[31,w1,517,w0,w2,w25],[31,w1,517,w2,w10,w26],[31,w1,w0,w28,w7,w24],[31,w1,w0,w2,24309,w3],31::w1::w0::15500::t7,31::w1::w0::18944::t1,[31,w1,w2,18975,w3,w26],[31,511,w0,w33,6114,w2],31::2116::w8::t35,31::2534::t56,[31,w0,w40,w2,w18,w14],[35,w1,w0,w2,w3,w22],[w1,511,w0,w33,w42,w2],[w1,w0,w46,w2,w24,w22],[w1,w0,w36,w44,w2],[w1,w0,w2,w35,w22],511::w0::w7::w4::t11] else [31::35::w1::t0,[31,w1,999,w2,w3,w26],[31,w1,w0,w11,w4,w35],[31,w1,w0,w11,w10,w27],[31,w1,w0,w4,w12,w17],31::3578::t32,31::w0::w7::w4::t23]) else (if i < 255 then [[31,w1,w0,4256,w15,w12],[31,w1,w0,18711,w15,w13],[31,w8,w2,w4,w10,w38],w1::511::w5::w15::t3,[511,w0,w2,w12,w9,w25]] else [[31,35,w1,w0,w2,w35],[31,35,w1,w0,13483,w3],31::35::w1::3687::t2,[31,w1,615,w7,w3,w26],31::w1::w50::w0::t10,[31,w1,w0,4256,w15,w3],31::511::w29::w7::t6,31::2116::w8::t54,31::2534::w0::t54,31::w0::3687::t40,31::w0::w7::w41::t4,[w1,w0,w21,w2,w11,w12],[511,w0,w2,w11,w10,w9]])))

def b6 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then b6g0 i else b6g1 i) else (if (i / 8) < 3 then b6g2 i else b6g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then b6g4 i else b6g5 i) else (if (i / 8) < 7 then b6g6 i else b6g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then b6g8 i else b6g9 i) else (if (i / 8) < 11 then b6g10 i else b6g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then b6g12 i else b6g13 i) else (if (i / 8) < 15 then b6g14 i else b6g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then b6g16 i else b6g17 i) else (if (i / 8) < 19 then b6g18 i else b6g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then b6g20 i else b6g21 i) else (if (i / 8) < 23 then b6g22 i else b6g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b6g24 i else b6g25 i) else (if (i / 8) < 27 then b6g26 i else b6g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then b6g28 i else b6g29 i) else (if (i / 8) < 31 then b6g30 i else b6g31 i)))))

def b7g0 (i : ℕ) : List (List ℕ) :=
  (if i < 4 then (if i < 2 then (if i < 1 then [[31,w0,w28,w2,w11,w14],[w1,511,w0,w2,w11,w3,w9]] else [[31,w1,w0,w9,w25,w6],[31,w1,w8,w2,w4,w3,w27],[31,w15,w3,w26,w14],w1::w0::w5::t54]) else (if i < 3 then [31::w1::615::w0::t14,[31,w1,w0,w2,w4,w13],31::w0::w8::t35] else [[31,511,w0,w29,w2,w7,w3],31::w0::w8::t43,31::w0::w2::w4::w3::t16])) else (if i < 6 then (if i < 5 then [[31,w1,511,w0,w2,w13,w26],511::w0::w8::t46] else [31::35::w1::t33,[31,w1,w0,w42,w2],31::w0::w8::t54]) else (if i < 7 then [[31,w1,w47,w0,w2,w7,w3]] else [[31,w1,w0,w2,w23,w12],31::w1::w5::t0,[31,w0,w28,w2,w4,w14],[31,w0,w2,w23,w10],w0::w15::w3::t20])))

def b7g1 (i : ℕ) : List (List ℕ) :=
  (if i < 12 then (if i < 10 then (if i < 9 then [31::w1::w0::4256::t13,[31,w1,w3,w26,w6,w16],[31,511,w0,w2,w7,w3,w9],[31,w0,w21,w2,w7,w3],w1::511::w5::t36,w1::w0::w11::w7::t11] else [31::w1::517::t33,31::w1::w0::4256::t2,[31,w1,w5,w2,w4,w3,w27]]) else (if i < 11 then [[31,w1,w0,w2,w19,w24,w3],[31,w1,w0,w2,w20,w24,w3],[31,w0,w21,w2,w7,w10],[31,w2,w12,w26,w14]] else [[31,w1,w0,w2,w23,w3,w9],31::w1::w0::w31::t6,31::511::w0::w2::t21,[31,511,w2,w3,w10,w26],w1::w0::w29::w2::t25])) else (if i < 14 then (if i < 13 then [31::w1::999::t33,31::w1::w0::4256::t36,31::w1::w0::w40::w2::t30,31::w1::w0::w15::t30,31::511::w8::t36,w1::w0::w5::t44] else [31::w1::615::t42,[31,w1,w0,w5,w29,w3,w6],[31,w1,w0,w40,w2,w3,w18],[31,w1,w0,w15,w3,w18]]) else (if i < 15 then [[31,w1,w0,w21,7757,w2],[31,w1,w0,w2,w12,w13,28671],[31,w1,w5,w8,w2,w3,w6],[31,511,w0,w2,w3,w9,w25],w0::w5::t53] else [[31,w1,511,w28,w2,w26],[31,w1,w0,w21,w2,w11,w3],31::w1::w0::7757::t37,[w1,w0,w2,w11,w12,w9],511::w0::w5::t37])))

def b7g2 (i : ℕ) : List (List ℕ) :=
  (if i < 20 then (if i < 18 then (if i < 17 then [[31,w1,w0,w15,w3,w9,w18],31::w1::w11::w7::t3,[w1,w15,w3,w9,w22]] else [[31,w1,511,w2,w3,w26,w30],31::w1::615::w0::t12,[31,w1,615,w2,w3,w26,w6],[31,w1,w0,w21,w2,w11,w10],[31,w1,w0,w21,w2,w3,w25],[31,w1,w0,w2,w19,w41,w3],[31,w1,w21,w2,w3,w10,w26],[31,w1,w15,w3,w12,w26],[w1,511,w0,w2,w4,w19,w3]]) else (if i < 19 then [[31,w1,w32,w6],31::w0::w11::w4::t15,31::t34] else [31::w1::w0::w8::t44,31::w1::w0::w21::w2::t29,[31,w0,w29,w2,w7,w3],[w1,511,w0,w5,w28,w2],w1::w0::w11::w4::t11])) else (if i < 22 then (if i < 21 then [31::w1::608::t33,31::w1::w0::w15::t21,[31,w1,w15,w3,w10,w26],31::w0::w5::w15::t15,w0::w2::w3::w9::t20] else [31::w1::615::w0::t0,[31,w1,w0,w29,w2,w3,w18],[31,w1,w0,w46,w2,w19],31::w1::w0::w46::t19,31::w1::w8::w15::t3,31::w1::w32::t0,[31,w1,w28,w15,w26],[w1,511,w0,w5,w2,w3,w30],w1::w0::w5::w15::t11]) else (if i < 23 then [31::w1::w0::w21::t38,[31,w1,w0,w36,w2,w4,w12]] else [[31,w1,511,1160,w0,w29,w3],[31,w1,615,w0,3687,w2,w3],[31,w1,w0,w5,w2,16672,w3],31::w1::w0::w36::t38,[31,w1,w0,w15,w3,w9,w25],[31,511,w0,w8,w28,w2],31::w0::w11::w7::t4,[w1,615,w0,w2,w3,w6,w22],w1::w0::w21::w2::w3::t31,[w1,w0,w2,w4,w24,w3,w22]])))

def b7g3 (i : ℕ) : List (List ℕ) :=
  (if i < 28 then (if i < 26 then (if i < 25 then [[31,w1,w0,w21,w2,w4,w10],[31,w1,w0,w40,w2,w4,w12],[31,w1,w0,w2,w24,w3,w27]] else [31::w1::w0::w40::t38,[31,w1,w0,w2,w10,w18],[31,511,w0,w8,w2,w3,w30],31::w0::w8::w21::t37,[31,w0,w8,w2,w7,w23,w3]]) else (if i < 27 then [[31,w1,w0,w2,w7,w12,w9],[31,w1,w0,w2,w4,w24,w35]] else [[31,w1,w0,w28,w11,w7],31::w1::w11::w4::t3,31::w0::w8::t39,[w1,w0,w28,w15,w22]])) else (if i < 30 then (if i < 29 then [[31,w1,w0,w5,w19,w3,w6],[31,w1,w0,w8,w15,w3,w12],[31,w1,w0,w2,w12,w13,32255],[31,w1,w0,w2,w10,w9,w18],31::w0::w8::w15::t4] else [[31,w1,w0,w2,w12,w25],31::w1::w5::w15::t3,[31,w1,w21,w2,w26],[31,w1,w2,w12,w10,w26],[31,511,w0,w2,w4,w20,w3],w1::w0::w5::w29::t46,[w1,w0,w3,w6,w27,w22]]) else (if i < 31 then [[31,w1,511,w0,w15,w13],[31,w1,w0,w7,w4,w3,w12],[31,w1,w8,w2,w12,w9],31::w0::w7::t49] else [31::w1::w0::w2::w23::t9,31::w1::w0::w15::w3::t7])))

def b7g4 (i : ℕ) : List (List ℕ) :=
  (if i < 36 then (if i < 34 then (if i < 33 then [31::35::w1::w0::t51,[31,w1,511,w0,w3,w6,w30],31::w1::517::w0::t39,31::w1::608::w0::t44,[31,w1,w0,w5,w3,w45,w6],[31,w1,w0,w8,w28,w15],[31,w1,w0,w2,w12,w9,w25],[31,w1,w0,w11,w41,w3,w6],[31,w1,w0,w4,w24,w3,w6],[w1,w0,w2,w4,w19,w12]] else [[31,w1,w2,w3,w26,w30],w1::w0::w5::w2::t26]) else (if i < 35 then [31::w1::511::615::t32,[31,w1,w0,w28,w7,w4],[31,w1,w0,w2,w12,w18,w16],[w1,w0,w46,w2,w4,w22]] else [31::w1::639::t33,[31,w1,w0,w2,w3,w18,w16],[w1,w0,w21,w2,w22]])) else (if i < 38 then (if i < 37 then [[31,w1,w0,w2,w19,w3,w18],31::w0::w8::w29::t37] else [[31,w1,w0,10256,w2,w19],[31,w1,w0,w2,w3,w35],31::w1::w0::w11::t49,31::w1::w5::w29::t36,[31,w0,w8,w21,w2],31::w0::w8::w2::t26,w1::w0::w5::w2::t18]) else (if i < 39 then [31::w1::511::w0::w29::t5,[31,w1,w0,w5,w2,w3,28672],31::w1::w0::w5::t39,[31,w1,w0,w28,w11,w4],[31,w0,w3,w6,w16,w14]] else [[31,w1,1160,w0,w29,w3],31::w1::w0::w5::w15::t4,31::w1::w55::t0])))

def b7g5 (i : ℕ) : List (List ℕ) :=
  (if i < 44 then (if i < 42 then (if i < 41 then [[31,w1,w0,w5,w28,w15],[31,w1,w0,w2,w3,w18,w45],[31,w1,w32,w15,w3],31::w15::t50,[w1,w0,w5,w2,w11,w3,w18]] else [[31,w1,w0,w5,w2,w3,29154],[31,w1,w0,w2,w7,w3,w45],[31,w1,w0,w2,w3,w56],[31,w1,w5,w2,w10,w9],[31,w1,w8,w2,w19,w3],31::w0::w8::w2::t18]) else (if i < 43 then [[31,w1,615,w2,w9]] else [[31,w1,511,w0,w2,w13,w9],31::w1::517::w0::t37,31::w1::w0::w21::t5,31::w1::w32::w15::t3,[31,w0,w5,w2,w19,w3,w14]])) else (if i < 46 then (if i < 45 then [31::w1::511::1024::t41,31::w1::511::w0::t0,31::w0::w5::w29::t37,31::w0::w32::t47,[w1,511,w0,w5,w2,w3,w6],[w1,w0,w5,w2,w19,w3,w12]] else []) else (if i < 47 then [31::w1::w0::w40::t5,[31,w1,w0,w15,w13],[31,w0,w2,w7,w3,w38]] else [[31,w1,w0,w2,w4,w20,w12],[31,w1,w0,w2,w3,w13,w30],31::615::w0::w2::t40,[31,w0,w5,w2,w3,w45,w14],[31,w0,w8,w2,w7,w3,w25],31::w0::w32::w2::t50,31::w0::w40::w2::w3::t16,[31,w0,w2,w4,w20,w10],[31,w0,w2,w4,w24,w3,w14],31::w0::w15::w3::t16])))

def b7g6 (i : ℕ) : List (List ℕ) :=
  (if i < 52 then (if i < 50 then (if i < 49 then [31::136::w1::511::t41,[31,w1,w51,w0,w5,w2,w3],[31,w1,w0,w5,w29,w28,w2],[31,w1,w0,w5,w21,w2],[31,w1,w0,w3,w6,w30],[31,511,w0,w8,w2,w3,w6],[w1,511,w0,w2,w3,w12,w30],[w1,w0,w5,w2,w3,w12,w45]] else [31::w1::615::w0::t13,[31,w1,w5,w2,w20,w3]]) else (if i < 51 then [[31,w1,w51,w0,w5,w2,w10],[31,w1,w0,w2,w4,w19,w10],[31,w1,w0,w2,w3,w18,w27]] else [[31,w1,w0,w2,w18,w6],31::w0::w8::w2::w20::t4,[31,w0,w28,w15,w14]])) else (if i < 54 then (if i < 53 then [31::w1::615::w0::t10,[31,w1,w5,w2,w19,w3,w9]] else [[31,w0,w3,w6,w14,w27],[31,w5,w8,w2,w7,w3]]) else (if i < 55 then [[31,w1,1092,w2,w11,w31,w3],31::w1::w0::w29::t5,[31,w1,w0,w2,w9,w18,w6]] else [[31,w1,w5,w8,w2,w3,w18],31::w1::w8::w2::t12])))

def b7g7 (i : ℕ) : List (List ℕ) :=
  (if i < 60 then (if i < 58 then (if i < 57 then [[31,w1,511,w2,w3,w9,w30],[31,w1,w5,w2,w3,w9,w45],[31,w1,w2,w4,w24,w3,w9]] else [31::258::w1::w0::w2::t30,[31,w1,w0,w2,w3,w25,w27],31::511::w0::w21::t2]) else (if i < 59 then [[31,w1,w0,w2,w25,w6],[31,w1,w8,w2,w3,w9,w27],[31,w0,w46,w2,w4,w14]] else [[31,w1,w0,w2,w13,w9],31::w1::w8::w2::t0,[w1,w0,w5,w2,w12,w6]])) else (if i < 62 then (if i < 61 then [31::w1::2116::t56,[w1,511,w0,w2,w12,w9]] else [[31,w1,511,w0,w29,w15,w3],[31,w1,w0,w2,w4,w12,w27],[31,w1,w0,w2,w9,w25,w6],31::w0::w8::w2::w3::t22]) else (if i < 63 then [31::w1::511::w0::w33::t5,[31,w1,615,w0,w2,w3,w16],31::w1::w0::3687::t2,[31,w0,w40,w2,w14]] else [[31,w1,w0,w5,w28,w2,w19],31::w1::w5::w2::t12,31::w1::w8::w4::t1,[31,511,w0,w2,w3,w10,w30],[31,w0,w8,w2,w3,w10,w38]])))

def b7g8 (i : ℕ) : List (List ℕ) :=
  (if i < 68 then (if i < 66 then (if i < 65 then [[31,w1,615,w3,w26],[31,w1,w0,w2,w4,w10,w27],[31,w1,w0,w3,w16,w17],[w1,w0,w2,w3,w12,w30]] else []) else (if i < 67 then [[31,w1,511,w0,w15,w3,w9],[31,w1,w0,w21,w15,w3],[31,w1,w5,w2,w3,w9,w27],[31,w0,w8,w2,w10,w6]] else [[31,w1,511,w0,w28,w2,w30],[31,w1,w0,w5,w28,w2,w45],[31,w1,w0,w28,w2,w4,w24],31::w1::w5::w2::t0,w1::w0::w2::w11::w3::t30])) else (if i < 70 then (if i < 69 then [[31,w1,w0,w21,w15,w10],[31,w1,w0,w40,w15,w12],[31,w1,w0,w2,w13,w16],[31,w1,w0,w3,w16,w27]] else [[31,w1,517,w0,w2,w3,w6],[31,w1,w0,w40,w15,w3],[31,w1,w0,w2,w12,w13,w6],[31,w0,w2,w3,w12,w16,w14]]) else (if i < 71 then [[31,w1,w0,w5,w7,w19,w3],[w1,615,w0,w3,w22]] else [31::w1::w47::t32,31::w1::w5::w4::t1,[w1,511,w0,w2,w19,w3]])))

def b7g9 (i : ℕ) : List (List ℕ) :=
  (if i < 76 then (if i < 74 then (if i < 73 then [[31,w1,999,w0,w2,w3,w6],31::w1::w0::w2::w15::t30,[31,w1,w0,w9,w6,w16],[31,w1,w2,w3,w9,w30],w1::w0::w5::w2::t44] else [31::w1::615::w0::w2::t9]) else (if i < 75 then [[31,w1,615,w0,w7,w3,w6],[31,w1,w0,w11,w7,w41,w3],[31,w1,w0,w7,w4,w24,w3]] else [[31,w1,511,w0,w2,w3,w63],[31,w1,615,w0,w8,w3],31::w1::w0::w21::t13,[31,511,w0,w2,w10,w9]])) else (if i < 78 then (if i < 77 then [[31,w1,511,w0,w2,w31,w13],[31,w1,w0,w49,w2,w4],31::w1::w0::w36::t13,[31,w1,w0,w2,w57,w3]] else [[31,w1,615,w0,w2,w3,w27],[31,w1,w0,w5,w2,w10,w6],[31,w1,w0,w29,w15,w3],31::w1::w0::w36::t2,[w1,w0,w2,w24,w3,w22]]) else (if i < 79 then [[31,w1,615,w0,w11,w3,w6],31::w1::w51::w0::t37,31::w1::w0::w33::t5,[31,w1,w0,w11,w7,w23,w3],[31,w1,w0,w11,w4,w24,w3],31::w1::w2::w4::t30] else [31::340::w1::511::t36,[31,w1,w0,w3,w17,w27],[31,w1,w2,w4,w3,w18],[31,w0,w2,w3,w10,w30],511::w0::w8::w2::t25])))

def b7g10 (i : ℕ) : List (List ℕ) :=
  (if i < 84 then (if i < 82 then (if i < 81 then [31::w1::511::w0::8328::t5,[31,w1,615,999,w0,w3],[31,w1,w0,w2,w24,w35]] else [[31,w1,615,w0,w2,w9,w6],[31,w1,w0,w21,w2,w10,w9],[31,w1,w0,w40,w2,w12,w9],31::w1::w0::w40::t10,[31,w1,w0,w15,w12,w9]]) else (if i < 83 then [18::31::w1::w0::w2::t29,31::w1::w8::w2::w3::t30,[31,w1,w2,w4,w3,w9,w18],[31,w1,w2,w23,w3,w26]] else [[31,w1,615,w0,w5,w3],[31,w1,w0,w5,w2,w3,30120],[31,w1,w0,w28,w2,w30],31::w1::w0::w9::t27,[31,511,w0,w2,w20,w3],[511,w0,w5,w2,w7,w3]])) else (if i < 86 then (if i < 85 then [[31,w1,w0,w15,w10,w9]] else [[31,w1,615,w0,w4,w3,w6],[31,w1,w0,w46,w7,w4],[31,w1,w0,w11,w4,w41,w3],31::w0::w2::w12::t8,[w1,511,w0,w5,w2,w3,w18],[w1,511,w0,w2,w11,w3,w13]]) else (if i < 87 then [31::w1::w50::t33,31::w1::w0::w24::t1,31::w5::w2::w4::t15,w1::511::w0::w11::t1,[w1,w0,w2,w19,w12]] else [31::w0::w8::w2::t39,w1::w5::w2::w4::t11,511::w5::w8::t2])))

def b7g11 (i : ℕ) : List (List ℕ) :=
  (if i < 92 then (if i < 90 then (if i < 89 then [31::w1::w0::8200::t35,[w1,w0,w2,w23,w3,w22]] else [[31,w1,w0,w46,w11,w4]]) else (if i < 91 then [[31,w1,511,w0,w2,w15,w13],[31,w1,w50,w0,w5,w2,w3],31::w0::w8::w2::t24] else [[31,w1,w0,w2,w3,w63],w2::w3::w26::t20])) else (if i < 94 then (if i < 93 then [[31,w1,w0,w2,w31,w13]] else [[31,w1,w0,w2,w3,w30,32392],31::w1::w0::w41::t1,[31,511,w0,w2,w7,w3,w13],31::511::w0::w2::t9]) else (if i < 95 then [[31,w1,w8,w2,w4,w3,w12],31::511::w0::w7::t1,31::615::w0::t15,31::w8::w2::t49] else [31::340::w1::t36,[31,w1,511,w0,w33,w2,w3],[31,w1,639,w0,w2,w3,w6],[31,511,w0,w2,w3,w38]])))

def b7g12 (i : ℕ) : List (List ℕ) :=
  (if i < 100 then (if i < 98 then (if i < 97 then [[31,w1,w0,w15,w3,w45],[31,511,w0,w8,w2,w3,w25]] else [[31,w1,w0,w2,w24,16883,w3],[31,w1,w0,w2,w23,18975,w3],31::w1::w0::w23::t1]) else (if i < 99 then [[31,w1,w8,w28,w2,w4]] else [[31,w1,511,1092,w2,w31,w3],31::w1::w0::w21::w2::t9])) else (if i < 102 then (if i < 101 then [[31,w1,511,w0,w2,w3,w27],[31,w1,w0,w29,w2,w19,w3],[31,w1,w0,w2,w12,w18,32735],31::w1::w5::w2::w3::t29,31::w3::w26::t8,w1::w0::w2::w11::t7] else [[31,w1,w0,w5,w2,w23,w3],31::w1::w0::w21::t55,[31,w1,w0,w2,w20,w12],[31,w0,w2,w20,w10],31::w0::w2::w24::t15,[w1,w0,w5,w2,w7,w12],w1::w0::w2::w11::t17]) else (if i < 103 then [[31,w1,w0,w5,4256,w2,w3],[31,w1,w0,w21,w2,w52],[31,w1,w0,w2,w3,w30,32528],31::w8::w7::t6,w1::w5::w11::t6] else [[31,w1,615,639,w0,w3],31::w1::w0::w2::w52::t4,[31,w1,w0,w2,w12,w9,w16],[31,w1,w0,w2,w10,w16]])))

def b7g13 (i : ℕ) : List (List ℕ) :=
  (if i < 108 then (if i < 106 then (if i < 105 then [[31,w1,511,w0,w2,w9,w6],[31,w1,w0,w29,w2,w3,w45],[31,w1,w0,w21,w2,w6],[31,w1,w0,w2,w19,w10],[31,w1,w0,w15,w3,w38],[31,w1,w9,w18,w6],[31,w0,w8,w29,w2,w7,w3],[w1,w0,w5,w29,w2,w11,w3]] else [31::w1::w5::w2::t49,[31,w0,w8,w2,w7,w12]]) else (if i < 107 then [[31,w1,w0,w5,w15,w3,w18],[31,w1,w5,w28,w2,w4],w0::w3::t52] else [31::w1::w0::w4::w3::t28])) else (if i < 110 then (if i < 109 then [[31,w1,511,w0,w4,w3,w6],[31,w1,w0,w2,w3,w6,w30],[31,w1,w0,w2,w10,w45],31::w0::w2::w7::t7,31::w0::w2::w41::t15,[w1,w0,w5,w2,w11,w10]] else [[31,w1,w0,w2,w24,w61,w3],31::w1::w8::w11::t6,31::w1::w11::t0,31::w0::w2::w7::t17]) else (if i < 111 then [31::w1::w0::w33::t13,[31,w1,w0,w2,w12,w13,w18],31::w1::w2::w24::t3] else [[31,w1,517,w0,w2,w7,w3],31::w1::w0::w33::t2,[31,w1,w0,w2,w3,w13,w18],[31,w1,w0,w2,w12,w17],[31,w1,w5,w8,w15,w3],[31,w1,w9,w25,w6]])))

def b7g14 (i : ℕ) : List (List ℕ) :=
  (if i < 116 then (if i < 114 then (if i < 113 then [[31,w1,615,w0,3687,w3,w6],[31,w1,w0,w29,w2,w3,w38],[31,w0,w5,w29,w2,w7,w3],[31,w0,w8,w2,w11,w10],w1::511::w0::w2::w3::t30] else [[31,w1,w0,w21,w42,w2,w3],31::w1::w5::w7::t6,[31,w0,w2,w10,w38]]) else (if i < 115 then [[31,w1,511,w2,w13,w26],31::w1::w0::w11::w3::t22] else [[31,w1,1092,w2,w31,w3],[31,w1,w0,w21,w42,w2,w10],[31,w1,w0,w2,w19,w20,w3],[31,w1,w0,w2,w12,w27],[31,w1,w2,w3,w12,w13,w26]])) else (if i < 118 then (if i < 117 then [[31,w1,w0,w2,w12,w18,28671],31::w1::w4::t0,[31,w0,w5,w2,w7,w10],w0::w2::w11::t16] else [[31,w1,w0,w2,w24,w3,w12],511::w0::w2::w11::t4]) else (if i < 119 then [31::35::w1::w0::t38,[31,w1,w0,w5,w2,w10,w18],[31,w1,w0,w46,w2,w4,w24],[31,w1,w0,w2,w4,w35],[31,w1,w0,w2,w12,w9,w27],[31,w1,w0,w2,w10,w27],w1::511::w0::w5::t5,w0::w8::w2::w3::t31] else [[31,w1,w0,w2,w19,w3,w45],[31,w1,w0,w11,w10,w6],31::w0::w5::t40,w1::w0::w5::w2::w3::t7])))

def b7g15 (i : ℕ) : List (List ℕ) :=
  (if i < 124 then (if i < 122 then (if i < 121 then [31::w1::w0::w2::w24::t4,31::w5::w8::t10] else [31::322::w1::w0::w2::t30,[31,w1,w0,w28,w2,w24],[31,w1,w0,w2,w10,w9,w27],31::w1::w2::w23::t3,[w1,511,w0,w28,w2,w11]]) else (if i < 123 then [31::w1::w0::w2::w4::t7,31::511::w0::w8::t5,w1::w0::w5::w2::w3::t23] else [31::w1::511::615::t33,[31,w1,w0,w29,w2,w31,w3],[31,w1,w0,w2,w4,w3,w13],[31,w1,w0,w4,w12,w6],31::w0::w8::w2::w3::t7,[w1,511,w0,w2,w11,w3,w30],[w1,w0,w5,w2,w11,w3,w45]])) else (if i < 126 then (if i < 125 then [[31,w1,615,w2,w3,w26],[w1,511,w0,w2,w4,w3,w12]] else [511::w0::t48]) else (if i < 127 then [31::w1::w0::w42::t2,[31,w1,w0,w4,w10,w6],[31,w1,w15,w3,w9,w18],31::w0::w8::w2::w3::t23,[31,w0,w2,w12,w18,w14]] else [31::w1::511::w29::t38,[31,w0,w2,w3,w18,w14]])))

def b7g16 (i : ℕ) : List (List ℕ) :=
  (if i < 132 then (if i < 130 then (if i < 129 then [[31,w1,615,w0,w9],31::w1::w0::w42::t10,[31,w1,w0,w2,w31,w3,w9],[31,w1,w0,w2,w23,w3,w12],[31,w1,w0,w7,w24,w3],31::w0::w2::w23::t4] else [31::w1::w0::4256::t46,[31,w1,w0,w2,w19,w3,w27],[31,w1,w0,w2,w20,w3,w27],[31,w1,w0,w2,w12,w18,w14],[31,511,w0,w28,w2,w7],31::w0::w8::w2::w7::t9]) else (if i < 131 then [[31,w1,w0,w5,10256,w2,w19],[31,w1,w0,w32,w2,w3,w18],[31,w1,w0,w49,w2],[31,w1,w0,w11,w19,w3,w6],[31,w1,w2,w13,w26],[31,w0,w2,w3,w9,w18,w14],[w1,615,w0,w2,w3,w22],w2::w3::w9::t20] else [31::w1::615::t0,[31,511,w0,w2,w7,w3,w30],[31,w0,w8,w2,w7,w3,w38],31::w0::w21::w2::w7::t4,[31,w2,w3,w12,w26,w14]])) else (if i < 134 then (if i < 133 then [[31,w1,511,w2,w4,w3,w9],[31,w1,1160,w0,w5,w29,w3],[31,w1,w0,w28,w2,w23],[31,w1,w0,w2,w4,w53,w3],[31,w1,w0,w2,w4,16672,w3],[31,w1,w0,w2,w9,w6,w16],[31,w1,w0,w11,w24,w3]] else [31::w1::w0::w15::w3::t30,[31,w1,w15,w3,w9,w25]]) else (if i < 135 then [[31,w1,511,w0,w2,w13,28671],[31,w1,w5,w8,w2,w19,w3],31::511::w0::w2::w3::t29,w1::w0::w5::t5] else [[31,w1,615,w0,w8,w2,w3],[31,w1,w0,w21,7757,w2,w3],[31,w1,w0,w2,w4,16883,w3],[31,w1,w0,w7,w41,w3],31::w0::w2::w11::t50,[31,w28,w2,w26,w14],w1::w0::w2::w11::t26,w0::w5::w2::w3::t16])))

def b7g17 (i : ℕ) : List (List ℕ) :=
  (if i < 140 then (if i < 138 then (if i < 137 then [31::w1::w0::w4::t44] else [[31,w1,511,w15,w3,w26],[31,w1,w0,w21,7757,w2,w10],[31,w1,w0,w4,w19,w3,w6],[31,w1,w0,w4,w20,w3,w6]]) else (if i < 139 then [[31,w1,w5,w8,w2,w3,w45],[31,w1,w8,w2,w4,w24,w3],31::w0::w8::t5,31::w0::w2::w4::t16,[w1,w0,w5,w2,w7,w31,w3]] else [31::511::w0::w2::t49,w1::511::w0::w11::t6,w1::w0::w2::w11::t18])) else (if i < 142 then (if i < 141 then [31::w1::615::999::t32,[31,w1,w0,w2,w12,w13,w26],31::w1::w0::w11::t39,w1::w0::t45] else [[w1,511,w0,w5,w15,w3],w0::w28::w2::t20]) else (if i < 143 then [[31,w0,w8,w2,w7,w31,w3],[w1,w0,w2,w4,w3,w27,w22]] else [[31,w1,511,w0,w28,w2,w4],[31,w1,615,w0,w5,w2,w3],[31,w1,w0,w2,w9,w6,w17],31::w1::w0::w11::t24,31::w1::w29::t38,[31,w0,w21,w2,w7],31::w0::w2::w7::t26,31::w5::w2::t50,[w1,w0,w11,w7,w12]])))

def b7g18 (i : ℕ) : List (List ℕ) :=
  (if i < 148 then (if i < 146 then (if i < 145 then [[31,w1,w0,w5,w2,w18,w6],31::w1::w0::w11::t51,31::w1::w8::t51] else [[31,w1,w0,w2,w12,w10,w18],[31,511,w0,w8,w15,w3]]) else (if i < 147 then [[31,w1,w50,w0,w2,w3,w6],[31,w1,w0,w4,w41,w3],[31,w1,w5,w2,w4,w24,w3]] else [[31,w1,511,w0,w2,18944,w3],[31,w1,w0,w2,w4,w61,w3],31::w1::w0::w4::t39,[31,w1,w2,w4,w12,w9],31::511::w0::w7::t6,31::w0::w2::w7::t18])) else (if i < 150 then (if i < 149 then [[31,w1,511,w0,w2,w13,32255],[31,w1,w0,w40,w2,w18],31::w1::w0::7757::t2] else [[31,w1,w8,w46,w2,w4]]) else (if i < 151 then [22::31::w1::w0::w2::t29,31::128::w1::w0::w2::t30,[31,w1,w0,w21,w2,w11],31::w1::w0::7757::t10,31::w1::w0::w4::t24,[31,w1,w21,w2,w3,w26]] else [[31,w1,511,w0,w15,w3,w13],31::w1::615::w0::t44,31::w1::w0::3687::t1])))

def b7g19 (i : ℕ) : List (List ℕ) :=
  (if i < 156 then (if i < 154 then (if i < 153 then [[31,w1,w0,w21,w2,w25],31::w1::w0::w2::w12::t29,31::w1::w5::t51,[31,w1,w21,w2,w10,w26],[31,w1,w15,w12,w26],[31,w0,w2,w4,w19,w3,w14]] else [[31,w1,w0,w11,w31,w3,w6],[w1,w0,w2,w4,w19,w3,w12]]) else (if i < 155 then [31::w1::511::t0,31::615::w0::t47,[31,w0,w5,w28,w2,w14],[w1,w0,w11,w4,w12]] else [[31,w1,w15,w10,w26]])) else (if i < 158 then (if i < 157 then [[w1,w0,w5,w15,w12],[w1,w0,w21,w2,w3,w22]] else [[31,w1,w0,w21,w2,w4],31::w1::w0::w2::w4::t26,[31,w1,w5,w46,w2,w4]]) else (if i < 159 then [[31,w1,w0,w36,w2,w4],31::w0::w8::w21::t2,[31,w0,w11,w7,w10],w1::w0::w21::w2::t31] else [w1::511::w0::t44])))

def b7g20 (i : ℕ) : List (List ℕ) :=
  (if i < 164 then (if i < 162 then (if i < 161 then [[31,w1,511,w0,w29,w3,w6],[31,w1,w0,w40,w2,w4],31::w0::w8::w21::t10] else [[31,w1,w0,w2,w4,w3,w30],[31,w1,w2,w4,w19,w3,w9]]) else (if i < 163 then [31::w1::615::w0::t39,[31,w1,w0,w11,w7,w3,w9],[w1,w0,w15,w3,w9,w22]] else [31::w1::615::639::t32,[31,w1,w0,w8,w15,w12],[31,w1,w0,w2,18944,w3],[31,w0,w8,w15,w10]])) else (if i < 166 then (if i < 165 then [[31,w1,w47,w0,w5,w2,w3],[31,w1,w0,w32,w6],31::w1::w0::w21::t43,31::w0::t34,[w1,511,w0,w5,w2,w19,w3],w1::w0::w5::w29::t13] else [[31,w1,w0,w7,w4,w12],[31,w0,w7,w4,w10]]) else (if i < 167 then [[31,w1,511,w0,w2,w13,w30],31::w1::615::w0::t51,31::w1::w0::w21::t54,31::w1::w0::w40::t35,31::w1::w0::w15::t7,[31,w0,w2,w4,w3,w14,w27],w0::w2::w3::t52] else [31::w1::w0::w32::t0,31::w1::w0::w40::t43,31::w1::w0::w15::t17])))

def b7g21 (i : ℕ) : List (List ℕ) :=
  (if i < 172 then (if i < 170 then (if i < 169 then [[31,511,w0,w8,w2,w20,w3],31::w0::w2::w4::w20::t4,[w1,511,w0,w5,w2,w3,w45],w1::511::w0::w15::t11] else [[31,w1,w0,w5,w21,w2,w3]]) else (if i < 171 then [[31,w1,w0,w5,w29,w15,w3],[31,w1,w0,w2,w18,w16]] else [[31,w1,w0,w5,w21,w2,w10],[31,w1,w0,w2,w12,w18,w6],[31,w1,w0,w11,w7,w3,w16],31::w0::w8::w29::t10])) else (if i < 174 then (if i < 173 then [31::35::w1::t32,31::68::w1::511::t41,[31,w1,w0,w28,w2,w4,w19],[31,w1,w0,w28,w2,w4,w20],[31,w1,w0,w46,w2,w24],[31,w1,w0,w2,w35],[31,w1,w0,w11,w7,w19,w3],[31,w1,w0,w11,w7,w20,w3],[31,w1,w0,w11,w4,w10],[31,w1,w5,w2,w4,w3,w18]] else []) else (if i < 175 then [[31,w1,w0,w5,w15,w10]] else [31::35::w1::w0::t36,31::204::w1::w0::t38,31::w1::w0::w29::t43])))

def b7g22 (i : ℕ) : List (List ℕ) :=
  (if i < 180 then (if i < 178 then (if i < 177 then [31::w1::511::w15::t3,31::w1::517::t32,31::w1::2052::w0::w2::t28,31::w1::w0::w29::t1,w1::511::w0::w29::t46] else []) else (if i < 179 then [31::w1::517::w0::t10,[31,w1,w0,w2,18975,w3]] else [31::w1::999::t32,[31,w1,w50,w0,w5,w3,w6],[31,w1,w0,w2,w12,w13,w9],[31,w1,w0,w7,w4,w19,w3],31::w0::w5::w2::t40,[w1,w0,w5,w2,w19,w12],w1::w0::w5::w2::t14])) else (if i < 182 then (if i < 181 then [31::w1::511::2116::t41,[31,w1,511,w0,w32,w2,w3],31::w1::1024::t56,31::w1::3076::w0::w2::t28,[31,511,w0,w8,w2,w3,w38],31::511::w0::w21::t37] else [[31,w1,615,w0,w7,w3]]) else (if i < 183 then [4::31::w1::w0::t55,[31,w1,511,w0,w2,26624,w30],[31,w1,w0,w2,w13,w30],31::w1::w0::w11::w7::t9,[31,w1,w0,w11,w4,w3,w16],[31,w1,w9,w6,w16],31::511::w0::t39,31::w0::w40::t53,31::w0::w15::t16] else [[31,w1,w0,w11,w4,w20,w3],31::511::w0::w15::t4,31::w0::w40::t47,[w1,w0,w5,w2,w12,w45]])))

def b7g23 (i : ℕ) : List (List ℕ) :=
  (if i < 188 then (if i < 186 then (if i < 185 then [31::w1::511::w29::t36] else [[31,w1,511,w0,w2,w3,28672],31::w1::615::w0::t25]) else (if i < 187 then [[31,w1,w0,w32,w15,w3],[31,w1,w0,w2,w53,w3],[31,w1,w0,w2,16672,w3],[31,w0,w8,w2,w20,w10],31::w0::w15::t50,[w0,w8,w2,w7,w3,w22]] else [31::408::w1::511::t33,[31,w1,511,w0,w28,w15]])) else (if i < 190 then (if i < 189 then [[31,w1,615,w0,w2,w9],[31,w1,w0,w2,w12,w13,w16]] else [[31,w1,511,w0,w2,w13,w6],[31,w1,511,w0,w15,w3,w30],31::w1::511::w0::t51,[31,w1,w0,w5,w15,w3,w45],[31,w1,w0,w32,w15,w3,w9],31::w1::w0::w21::w15::t4,[31,w1,w0,w40,w15,w3,w12],[31,w1,w0,w2,16883,w3],[31,w1,w0,w2,w3,w13,w16]]) else (if i < 191 then [31::w1::w0::8200::w2::t30] else [31::w1::615::w2::t0,31::w1::w0::w19::t1,31::w1::w0::w20::t1,[31,w1,w11,w3,w26,w6],[31,511,w0,w8,w2,w31,w3],31::511::w0::w29::t37])))

def b7g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then (if i < 194 then (if i < 193 then [31::w1::615::w0::t6,[31,w1,w8,w2,w24,w3],w1::w0::w29::t46] else [[31,w1,w0,w7,w4,w3,w27],31::w1::w9::t27]) else (if i < 195 then [[31,w1,511,w0,w46,w2,w4],31::w1::w0::9224::w2::t30,31::w0::w8::w2::t9] else [[31,w1,511,w0,w29,w28,w2],31::w1::w0::w32::t13,[31,w1,w0,w3,w45,w6],31::w0::w8::w7::t1,[31,w0,w2,w12,w9,w14],w1::w0::w5::w11::t1])) else (if i < 198 then (if i < 197 then [31::w0::w8::t55,[w1,w0,w2,w3,w27,w22]] else [[31,w1,w0,w5,w2,w19,w10],31::w1::w0::w36::t46,[31,w1,w0,w11,w4,w3,w27],[31,w1,w9,w6,w27]]) else (if i < 199 then [[31,w1,511,w0,w31,w3,w6],[31,w1,615,w0,w2,w12,w6],31::w1::w0::4256::w2::t30,[31,w1,w0,w32,w2,w12,w9],31::w1::w0::w33::t35,31::w1::w0::w21::w2::t26,[31,w1,w0,w2,w4,w24,w12],[31,w1,w0,w2,26624,w30],[31,w0,w8,w2,w10,w38]] else [[31,35,w1,w0,w2,w3,w27],31::w1::517::w0::w2::t9,[31,w1,w0,w29,w2,w3,28672],[31,w1,w0,4256,w2,w3,w18],31::w1::w0::w33::t43,[31,w1,w0,w2,w19,16672,w3],31::w1::w2::w4::w3::t30,[w1,w0,w2,w3,w9,w27,w22]])))

def b7g25 (i : ℕ) : List (List ℕ) :=
  (if i < 204 then (if i < 202 then (if i < 201 then [[31,w1,w5,w2,w24,w3],31::w1::w29::t36,w1::w0::w2::t45] else [31::w1::517::w0::t55,[31,w1,615,w0,w2,w10,w6],[31,w1,w0,w5,w2,w10,w45],[31,w1,w0,w21,w15],31::w1::w0::w40::w2::t26,[31,w1,w0,w2,w4,w24,w10],[31,w1,w0,w2,w24,w3,w35],[31,w1,w0,w2,w61,w3],[31,w1,w0,w2,w3,28672],31::w1::w0::w15::t26]) else (if i < 203 then [31::w1::639::t32,[31,w1,w0,w8,w11,w3,w6],w1::w0::w2::w11::t30] else [31::408::w1::t33,[31,w1,w0,w3,w38,w6],[w1,w0,w5,w2,w31,w3],[w1,w0,w2,w11,w3,w18]])) else (if i < 206 then (if i < 205 then [[31,w1,w0,w40,w15],[31,w0,w2,w12,w16,w14],[w1,w0,w4,w3,w6,w22]] else [31::w1::w0::w5::w2::t9,[31,w1,w0,w2,w13,w6],31::w1::w0::w15::t18,[31,w0,w2,w3,w16,w14]]) else (if i < 207 then [[31,w1,w0,w5,w7,w3,w6],[31,w1,w0,w11,w31,w4,w3],31::w0::w2::w19::t15,[w1,w0,w2,w11,w3,w9,w18]] else [[31,w1,511,w0,w2,w3,32392],31::w1::w0::w5::t55,[31,w0,w8,w2,w31,w3],31::w0::w29::t37,w1::511::w5::t38,w1::w0::w2::w19::t11])))

def b7g26 (i : ℕ) : List (List ℕ) :=
  (if i < 212 then (if i < 210 then [] else (if i < 211 then [31::w1::w5::w8::t1,[31,w0,w37,w2,w4],[31,w0,w2,w3,w45,w14],[w1,w0,w44,w2,w4],w0::w5::w2::w11::t15] else [31::w1::w51::t32,[31,w1,w0,3687,w2,w3,w6],[31,w1,w0,w29,w28,w2],31::511::w8::t38])) else (if i < 214 then (if i < 213 then [[31,w1,w0,w36,w2],31::w1::w5::w2::t51] else [31::204::w1::511::t32,[31,w1,615,w3,w26,w6],31::w1::w51::w0::t10,[31,w1,w0,w29,w2,w3,w30],[31,w1,w0,w37,w2,w4],31::w1::w0::w2::w7::t30,[31,w1,w0,w2,w31,w3,w13],[31,w1,w0,w3,w6,w16,w17]]) else (if i < 215 then [[31,w1,w0,w21,w2,w9],[31,w1,w0,w2,w7,w3,w18],31::w1::w0::w31::t1] else [31::w1::w2::w19::t3])))

def b7g27 (i : ℕ) : List (List ℕ) :=
  (if i < 220 then (if i < 218 then (if i < 217 then [[31,w1,511,w0,w2,w3,32528],31::w1::w0::8328::t35,[31,w1,w0,w2,w23,w3,w56],31::511::w0::w2::w3::t22] else [[31,w1,w0,w40,w2,w9],[31,w1,w0,w2,w3,w30,w63],[31,w1,w0,w3,w6,w16,w27],31::w1::w8::w2::t30]) else (if i < 219 then [[31,w1,w0,w2,w3,w9,w30],[31,w1,w8,w2,w3,w18],31::w0::w2::w7::t21] else [[31,w1,615,w0,3687,w3],31::w8::w2::w7::t3,[w1,615,w0,w3,w6,w22],w0::w2::w4::w3::t20])) else (if i < 222 then (if i < 221 then [[31,w1,w0,w2,w3,w18,w25],[31,w0,w5,w2,w3,w18,w14],[31,w0,w2,w3,w14,w27],[w1,511,w0,w2,w11,w13]] else [[31,w1,w8,w2,w3,w9,w18],[31,511,w0,w2,w10,w6],31::w0::w11::t40,w1::w0::w2::w11::w3::t7]) else (if i < 223 then [31::340::w1::511::t32,[31,w1,w0,w2,w20,w3,w12],31::w0::w2::w20::t4,[w1,w0,w5,w2,w7,w3,w12],[w1,w5,w2,w4,w12]] else [[31,w1,w0,w5,w2,w3,31152],[31,w1,w0,w32,w2,w3,w27],[31,w1,w0,w21,w2,w52,w3],[31,w1,w0,w46,w2,w4,w19],[31,w1,w0,w46,w2,w4,w20],[31,w1,w0,w2,w3,32392],[31,w1,w0,w2,w12,w10,w16],[31,w0,w2,w3,w9,w14,w27]])))

def b7g28 (i : ℕ) : List (List ℕ) :=
  (if i < 228 then (if i < 226 then (if i < 225 then [[31,w1,615,w0,w8,w3,w6],[31,w1,w0,w32,w2,w6],31::w0::w2::t34] else [[31,w1,w0,w21,w2,w52,w10],[31,w1,w0,w44,w2,w4],31::w1::w0::w2::w19::t4]) else (if i < 227 then [[31,w1,w0,w28,w2,w19],31::w1::w0::w28::t19,31::w1::w0::w2::w15::t7,[31,w0,w8,w2,w7,w3,w12]] else [[31,w1,w0,w32,w2,w9,w6],[31,w1,w0,w21,w2,w10,w6]])) else (if i < 230 then (if i < 229 then [[31,w1,w0,w3,w6,w17,w27],[31,511,w0,w2,w7,w13],31::w0::w4::t40] else [31::204::w1::t32,31::w1::615::999::t33,[31,w1,w0,w2,w3,w10,w45],[31,w1,w8,w2,w4,w12],31::511::w0::w2::w31::t4,31::w0::w2::w7::w3::t7,[31,w8,w2,w4,w10],w1::w0::w5::w2::w11::t4]) else (if i < 231 then [[31,w1,511,615,w0,w3],[31,w1,511,w0,w33,w2],[31,w1,w0,w28,w2,w45],[31,w1,w5,w2,w7,w3,w9],[31,w0,w8,w28,w2,w7],[w1,w0,w5,w28,w2,w11]] else [31::w1::w0::w33::t46])))

def b7g29 (i : ℕ) : List (List ℕ) :=
  (if i < 236 then (if i < 234 then (if i < 233 then [[31,w1,615,w0,w5,w3,w6],[31,w1,w0,w2,w3,32528],31::w1::w0::w7::t14] else [[31,w1,511,w0,w28,w2,w31],[31,w1,w0,w7,w19,w3],31::w1::w5::w2::t21,[31,w1,w11,w7,w3,w26],31::w0::w8::w2::w11::t4,[w1,w15,w3,w26,w22]]) else (if i < 235 then [[31,w1,w0,w21,w2,w17],31::w1::w0::w2::w12::t22,[31,w0,w2,w3,w10,w38]] else [[31,w1,511,w2,w3,w13,w26],31::w1::w5::w2::t29])) else (if i < 238 then (if i < 237 then [[31,w1,511,w3,w26,w6],[31,w1,w0,w29,w2,w3,w6],[31,w1,w0,w2,w52,w3],31::w1::w5::w29::t38,[w1,w0,w2,w11,w13]] else [[31,w1,511,w0,w2,w24,w3],[31,w1,w0,w11,w20,w3],31::w0::w5::w2::w7::t4,w1::w0::w5::t48,w0::w2::w11::w3::t16]) else (if i < 239 then [31::340::w1::t32,[31,w1,615,w9],[31,w1,w0,w2,w52,w10]] else [[31,w1,w0,10256,w2,w4,w19],[31,w1,w0,w2,w4,w3,w35],[31,w1,w0,w2,w9,w16],w1::511::w0::w5::t43,[w1,w0,w28,w2,w4,w22]])))

def b7g30 (i : ℕ) : List (List ℕ) :=
  (if i < 244 then (if i < 242 then (if i < 241 then [[31,w1,w5,w2,w7,w20,w3],[31,w1,w5,w2,w4,w10],w1::511::w0::w5::t1] else [31::340::w1::w0::t36,[31,w1,w0,w5,w28,w2,w7],31::w0::w8::t48,31::w5::w8::t37]) else (if i < 243 then [[31,w1,511,w0,w2,w4,w13],31::w1::w0::w4::t28] else [31::w1::w0::w4::t14,[31,w1,w8,w2,w4,w19,w3],31::511::w0::w8::t43,31::615::w0::t40])) else (if i < 246 then (if i < 245 then [31::511::w0::w8::t1,[31,w0,w2,w7,w13]] else [[31,w1,w5,w8,w28,w2],31::511::w0::w2::t24,31::w0::w2::w31::t4]) else (if i < 247 then [[31,w1,w0,w33,w2],[31,w1,w0,w2,w13,w18]] else [31::w1::w0::w11::t9,31::w1::w0::w7::t12,[31,w0,w2,w3,w12,w18,w14]])))

def b7g31 (i : ℕ) : List (List ℕ) :=
  (if i < 252 then (if i < 250 then (if i < 249 then [[31,w1,w0,w21,w42,w2],[w1,511,w0,w2,w3,w18]] else [31::w1::w0::w42::t37,[31,w1,w0,w28,w2,w31],31::w1::w0::w11::t22]) else (if i < 251 then [[31,w1,w0,w2,w9,w17],[31,w1,w0,w7,w3,w9,w27],[31,w1,w0,w9,w18,w6],[31,w1,w2,w12,w13,w26],w1::t45] else [[31,w1,511,w0,w31,w4,w3],[31,w1,w0,w2,w31,w3,w30],[31,w1,w0,w2,w23,w57,w3],31::w1::w0::w11::t12,31::w1::w0::w7::t0,[31,w1,w2,w3,w13,w26],[w1,511,w0,w29,w2,w11,w3],[w1,511,w0,w2,w3,w9,w18]])) else (if i < 254 then (if i < 253 then [31::w1::615::639::t33,31::w1::2052::t56,[31,w1,w0,w2,w24,w12],31::w2::w4::t50] else [31::w1::w50::t32,w0::w8::w2::t31]) else (if i < 255 then [[31,w1,w0,w11,w3,w9,w27],31::w1::w0::w4::t9,w1::w0::w5::t35] else [[31,w1,w0,w2,w24,w10],[31,w1,w0,w2,w3,w45,w6],31::w1::w0::w11::t0,[31,w1,w5,w2,w4,w3,w45],31::w1::w8::t0,w1::w0::w5::t43])))

def b7 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then b7g0 i else b7g1 i) else (if (i / 8) < 3 then b7g2 i else b7g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then b7g4 i else b7g5 i) else (if (i / 8) < 7 then b7g6 i else b7g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then b7g8 i else b7g9 i) else (if (i / 8) < 11 then b7g10 i else b7g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then b7g12 i else b7g13 i) else (if (i / 8) < 15 then b7g14 i else b7g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then b7g16 i else b7g17 i) else (if (i / 8) < 19 then b7g18 i else b7g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then b7g20 i else b7g21 i) else (if (i / 8) < 23 then b7g22 i else b7g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b7g24 i else b7g25 i) else (if (i / 8) < 27 then b7g26 i else b7g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then b7g28 i else b7g29 i) else (if (i / 8) < 31 then b7g30 i else b7g31 i)))))

def b8g0 (i : ℕ) : List (List ℕ) :=
  (if i < 4 then (if i < 2 then [] else (if i < 3 then [[w1,w0,w3,w6,w22]] else [])) else (if i < 6 then (if i < 5 then [] else [[31,511,w0,w2,w7,w3]]) else (if i < 7 then [] else [31::w1::w0::w8::t1])))

def b8g1 (i : ℕ) : List (List ℕ) :=
  (if i < 12 then (if i < 10 then (if i < 9 then [31::w1::w0::w2::t24] else []) else (if i < 11 then [] else [[31,w2,w3,w26,w14]])) else (if i < 14 then (if i < 13 then [[w1,w0,w2,w11,w12]] else []) else (if i < 15 then [] else [31::w1::w0::w5::t1])))

def b8g2 (i : ℕ) : List (List ℕ) :=
  (if i < 20 then (if i < 18 then (if i < 17 then [] else [w0::w2::w3::t20]) else (if i < 19 then [] else [31::w1::511::w0::t38])) else (if i < 22 then [] else (if i < 23 then [31::w1::w0::w2::t30] else [[31,w1,w0,w2,w7,w12],[31,w1,w0,w2,w3,w18]])))

def b8g3 (i : ℕ) : List (List ℕ) :=
  (if i < 28 then (if i < 26 then [] else (if i < 27 then [[31,w1,w0,w2,w3,w9,w18],31::w0::t40] else [[31,w1,w0,w2,w7,w3,w9],[31,w1,w2,w3,w12,w26]])) else (if i < 30 then [] else (if i < 31 then [31::w1::w0::w2::t21,31::w0::w5::t47] else [[31,w1,w0,w2,w11,w3,w9],31::w1::w8::t36,[31,w1,w28,w2,w26],w1::w0::w5::t46])))

def b8g4 (i : ℕ) : List (List ℕ) :=
  (if i < 36 then (if i < 34 then (if i < 33 then [] else [[31,w1,w0,w2,w3,w9,w25]]) else (if i < 35 then [[31,w1,w0,w2,w4,w12]] else [])) else (if i < 38 then (if i < 37 then [] else [[31,w1,w0,w2,w4,w10],[w1,w0,w28,w2,w22]]) else (if i < 39 then [31::w1::w0::w8::t46,31::w0::w8::t37] else [31::w1::w5::t36])))

def b8g5 (i : ℕ) : List (List ℕ) :=
  (if i < 44 then (if i < 42 then (if i < 41 then [31::w1::511::t41] else [31::w1::w0::w2::w3::t7]) else (if i < 43 then [[31,w1,w0,w8,w28,w2]] else [])) else [])

def b8g6 (i : ℕ) : List (List ℕ) :=
  (if i < 52 then (if i < 50 then (if i < 49 then [[31,w1,w0,w2,w4,w19,w3],[31,w1,w0,w2,w4,w20,w3]] else [31::w1::w0::w5::t37]) else (if i < 51 then [31::w1::615::t32,[31,w1,w0,w5,w28,w2],31::w2::t50] else [])) else [])

def b8g7 (i : ℕ) : List (List ℕ) :=
  (if i < 60 then (if i < 58 then (if i < 57 then [31::w1::t41] else [31::w0::w2::w3::t16]) else []) else (if i < 62 then (if i < 61 then [31::w1::w0::t0] else [[31,w0,w28,w2,w14]]) else (if i < 63 then [[31,w1,w0,w2,w4,w3,w27]] else [[31,w1,511,w0,w15,w3]])))

def b8g8 (i : ℕ) : List (List ℕ) :=
  (if i < 68 then [] else (if i < 70 then [] else (if i < 71 then [] else [[31,w1,511,w0,w29,w2,w3]])))

def b8g9 (i : ℕ) : List (List ℕ) :=
  (if i < 76 then (if i < 74 then [] else (if i < 75 then [] else [[31,w1,w0,w5,w2,w3,w6]])) else (if i < 78 then (if i < 77 then [31::w1::511::w0::t36,31::w1::w0::w21::t2] else []) else (if i < 79 then [31::w1::w0::w21::t10,31::w1::w0::w40::t13,[31,w1,w0,w15,w12]] else [31::w1::w0::w40::t2])))

def b8g10 (i : ℕ) : List (List ℕ) :=
  (if i < 84 then (if i < 82 then (if i < 81 then [] else [[31,w1,w0,w15,w10]]) else (if i < 83 then [31::w1::w0::w15::t3] else [])) else (if i < 86 then [] else (if i < 87 then [31::w0::w2::t40] else [31::w1::w0::w29::t2])))

def b8g11 (i : ℕ) : List (List ℕ) :=
  (if i < 92 then (if i < 90 then [] else (if i < 91 then [] else [[31,w1,w0,w2,w12,w9]])) else (if i < 94 then [] else (if i < 95 then [[31,w1,w0,w2,w10,w9]] else [])))

def b8g12 (i : ℕ) : List (List ℕ) :=
  (if i < 100 then [] else (if i < 102 then (if i < 101 then [31::w1::w0::w2::t28] else [31::w1::w0::w2::t14]) else (if i < 103 then [[31,w1,w0,w2,w19,w3],[31,w1,w0,w2,w20,w3]] else [])))

def b8g13 (i : ℕ) : List (List ℕ) :=
  (if i < 108 then (if i < 106 then [] else (if i < 107 then [[31,w1,w0,w2,w3,w45],[31,w0,w8,w2,w7,w3],w1::w0::w5::w2::t25] else [])) else (if i < 110 then (if i < 109 then [] else [[31,w1,511,w0,w2,w31,w3]]) else []))

def b8g14 (i : ℕ) : List (List ℕ) :=
  (if i < 116 then (if i < 114 then [] else (if i < 115 then [] else [[w1,w0,w2,w4,w3,w22]])) else (if i < 118 then (if i < 117 then [[31,w1,w0,w5,w2,w3,w18],31::w1::w0::w2::t12] else [[31,w1,w0,w5,w2,w7,w3],31::w1::w0::w11::t1]) else (if i < 119 then [] else [[31,w1,w0,w2,w3,w9,w27]])))

def b8g15 (i : ℕ) : List (List ℕ) :=
  (if i < 124 then (if i < 122 then (if i < 121 then [31::w1::w0::w2::t0] else [31::w1::w5::w8::t2]) else []) else (if i < 126 then (if i < 125 then [31::w1::w0::w4::t1] else [[31,w1,w0,w2,w31,w3]]) else []))

def b8g16 (i : ℕ) : List (List ℕ) :=
  (if i < 132 then [] else (if i < 134 then (if i < 133 then [31::w0::w2::w11::t15] else [w1::w0::w2::w11::t11]) else []))

def b8g17 (i : ℕ) : List (List ℕ) :=
  (if i < 140 then (if i < 138 then [] else (if i < 139 then [] else [31::w1::615::t33,31::w0::w2::w4::t15])) else (if i < 142 then [] else (if i < 143 then [] else [31::w1::w0::w2::w3::t30])))

def b8g18 (i : ℕ) : List (List ℕ) :=
  (if i < 148 then (if i < 146 then (if i < 145 then [[31,w1,w0,w2,w7,w3,w12]] else []) else (if i < 147 then [] else [[31,w1,511,w2,w3,w26]])) else (if i < 150 then (if i < 149 then [[31,w1,w0,w28,w2,w7],31::w1::w2::w4::t3] else []) else (if i < 151 then [] else [w1::511::w0::w5::t2])))

def b8g19 (i : ℕ) : List (List ℕ) :=
  (if i < 156 then (if i < 154 then (if i < 153 then [[31,w1,w0,w28,w2,w11]] else [[31,w1,w15,w3,w26]]) else (if i < 155 then [] else [[31,w1,w0,w2,w4,w3,w12],31::511::w0::w8::t2])) else (if i < 158 then [] else (if i < 159 then [31::w1::w0::w2::t49] else [[31,w1,w0,w28,w2,w4],31::w1::w0::t48,[w1,w0,w15,w3,w22]])))

def b8g20 (i : ℕ) : List (List ℕ) :=
  (if i < 164 then (if i < 162 then (if i < 161 then [] else [31::w1::511::w0::t43]) else (if i < 163 then [31::w1::511::t33,[31,w1,w2,w12,w26]] else [])) else (if i < 166 then (if i < 165 then [[31,w1,w0,w8,w15,w3]] else []) else (if i < 167 then [31::w1::w0::w7::t6,w1::w0::w5::t13] else [])))

def b8g21 (i : ℕ) : List (List ℕ) :=
  (if i < 172 then (if i < 170 then [] else (if i < 171 then [31::w1::w0::w11::t6,31::w1::t0] else [])) else (if i < 174 then (if i < 173 then [[31,w1,w0,w5,w15,w3],[w1,w0,w2,w3,w9,w22]] else [31::w1::w0::w8::t13,31::w0::w8::t10]) else []))

def b8g22 (i : ℕ) : List (List ℕ) :=
  (if i < 180 then (if i < 178 then (if i < 177 then [31::w1::t56] else [31::w1::w0::t43]) else (if i < 179 then [w1::511::w0::t46] else [])) else (if i < 182 then (if i < 181 then [[31,w1,w0,w5,w29,w2,w3]] else []) else (if i < 183 then [] else [31::w0::w15::t15])))

def b8g23 (i : ℕ) : List (List ℕ) :=
  (if i < 188 then (if i < 186 then (if i < 185 then [31::w1::w0::w5::t10] else []) else (if i < 187 then [31::w1::511::t36] else [])) else (if i < 190 then [] else (if i < 191 then [31::w1::w0::t44] else [])))

def b8g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then (if i < 194 then (if i < 193 then [31::w1::w15::t3,31::w0::t53] else [31::511::w0::t37]) else (if i < 195 then [] else [[31,w1,w0,w5,w2,w19,w3]])) else (if i < 198 then (if i < 197 then [31::w1::w0::w32::t2,31::w0::w2::t50] else [[31,w1,511,w0,w28,w2]]) else (if i < 199 then [] else [[31,w1,511,w0,w2,w3,w30],[31,w1,615,w0,w2,w3,w6],[31,w1,w0,w5,w2,w3,w45],31::w1::w0::w32::t36,31::w1::w0::w21::t37,31::w1::w0::w40::t46,[31,w1,w0,w2,w4,w24,w3],31::w1::w0::w15::t11])))

def b8g25 (i : ℕ) : List (List ℕ) :=
  (if i < 204 then (if i < 202 then (if i < 201 then [] else [31::w1::w0::t39]) else (if i < 203 then [31::w1::w0::w15::t4] else [[31,w1,w0,w28,w15]])) else (if i < 206 then (if i < 205 then [] else [31::w1::w0::t51]) else []))

def b8g26 (i : ℕ) : List (List ℕ) :=
  (if i < 212 then (if i < 210 then [] else (if i < 211 then [[31,w1,w0,w46,w2,w4]] else [[31,w1,w0,w21,w2],31::w1::w0::w2::t26])) else (if i < 214 then [] else (if i < 215 then [[31,w1,w0,w40,w2]] else [31::w1::w0::w2::t18])))

def b8g27 (i : ℕ) : List (List ℕ) :=
  (if i < 220 then [] else (if i < 222 then (if i < 221 then [] else [31::w1::w0::w2::w3::t28]) else (if i < 223 then [[31,w1,511,w0,w2,w3,w6]] else [])))

def b8g28 (i : ℕ) : List (List ℕ) :=
  (if i < 228 then [] else (if i < 230 then [] else (if i < 231 then [31::w1::w8::t38] else [])))

def b8g29 (i : ℕ) : List (List ℕ) :=
  (if i < 236 then [] else (if i < 238 then (if i < 237 then [] else [[31,w1,w0,w2,w12,w6]]) else (if i < 239 then [31::w1::w5::t38] else [])))

def b8g30 (i : ℕ) : List (List ℕ) :=
  (if i < 244 then [] else (if i < 246 then [] else (if i < 247 then [[31,w1,615,w0,w3]] else [])))

def b8g31 (i : ℕ) : List (List ℕ) :=
  (if i < 252 then [] else (if i < 254 then (if i < 253 then [[31,w1,w3,w26,w6]] else [[31,w1,w0,w2,w24,w3],w1::511::w0::w2::t25]) else []))

def b8 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then b8g0 i else b8g1 i) else (if (i / 8) < 3 then b8g2 i else b8g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then b8g4 i else b8g5 i) else (if (i / 8) < 7 then b8g6 i else b8g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then b8g8 i else b8g9 i) else (if (i / 8) < 11 then b8g10 i else b8g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then b8g12 i else b8g13 i) else (if (i / 8) < 15 then b8g14 i else b8g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then b8g16 i else b8g17 i) else (if (i / 8) < 19 then b8g18 i else b8g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then b8g20 i else b8g21 i) else (if (i / 8) < 23 then b8g22 i else b8g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b8g24 i else b8g25 i) else (if (i / 8) < 27 then b8g26 i else b8g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then b8g28 i else b8g29 i) else (if (i / 8) < 31 then b8g30 i else b8g31 i)))))

def b9g3 (i : ℕ) : List (List ℕ) :=
  (if i < 28 then (if i < 26 then (if i < 25 then [[31,w1,w0,w2,w7,w3]] else []) else []) else (if i < 30 then (if i < 29 then [31::w1::w0::w2::t25] else []) else []))

def b9g4 (i : ℕ) : List (List ℕ) :=
  (if i < 36 then (if i < 34 then [] else (if i < 35 then [] else [31::w1::w0::t38])) else [])

def b9g9 (i : ℕ) : List (List ℕ) :=
  (if i < 76 then (if i < 74 then (if i < 73 then [] else [31::w1::511::t32]) else []) else (if i < 78 then [] else (if i < 79 then [] else [[31,w1,w0,w15,w3]])))

def b9g11 (i : ℕ) : List (List ℕ) :=
  (if i < 92 then (if i < 90 then (if i < 89 then [31::w1::w0::t13] else []) else (if i < 91 then [] else [31::w1::w0::t10])) else (if i < 94 then (if i < 93 then [31::w1::w0::t36] else []) else []))

def b9g20 (i : ℕ) : List (List ℕ) :=
  (if i < 164 then (if i < 162 then [] else (if i < 163 then [] else [[31,w1,w2,w3,w26]])) else [])

def b9g21 (i : ℕ) : List (List ℕ) :=
  (if i < 172 then (if i < 170 then (if i < 169 then [] else [[w1,w0,w2,w3,w22]]) else []) else (if i < 174 then [] else (if i < 175 then [31::w1::w0::w8::t2] else [])))

def b9g22 (i : ℕ) : List (List ℕ) :=
  (if i < 180 then (if i < 178 then [] else (if i < 179 then [31::w1::t33] else [])) else (if i < 182 then [] else (if i < 183 then [31::w1::w0::w5::t2] else [])))

def b9g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then (if i < 194 then (if i < 193 then [] else [31::w0::t47]) else []) else [])

def b9g25 (i : ℕ) : List (List ℕ) :=
  (if i < 204 then (if i < 202 then [] else (if i < 203 then [31::w1::t36] else [])) else [])

def b9g26 (i : ℕ) : List (List ℕ) :=
  (if i < 212 then (if i < 210 then (if i < 209 then [] else [31::w1::w0::t46]) else []) else (if i < 214 then (if i < 213 then [31::w1::w0::t37] else [[31,w1,w0,w28,w2]]) else []))

def b9g29 (i : ℕ) : List (List ℕ) :=
  (if i < 236 then [] else (if i < 238 then [] else (if i < 239 then [31::w1::w0::w2::t1] else [])))

def b9 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then [] else (if (i / 8) < 3 then [] else b9g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then b9g4 i else []) else [])) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then [] else b9g9 i) else (if (i / 8) < 11 then [] else b9g11 i)) else [])) else (if (i / 8) < 24 then (if (i / 8) < 20 then [] else (if (i / 8) < 22 then (if (i / 8) < 21 then b9g20 i else b9g21 i) else (if (i / 8) < 23 then b9g22 i else []))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b9g24 i else b9g25 i) else (if (i / 8) < 27 then b9g26 i else [])) else (if (i / 8) < 30 then (if (i / 8) < 29 then [] else b9g29 i) else []))))

def b10g11 (i : ℕ) : List (List ℕ) :=
  (if i < 92 then (if i < 90 then (if i < 89 then [] else [0::31::w1::t32,31::w1::t32]) else []) else [])

def b10g24 (i : ℕ) : List (List ℕ) :=
  (if i < 196 then [] else (if i < 198 then [] else (if i < 199 then [] else [[31,w1,w0,w2,w3,32767]])))

def b10 (i : ℕ) : List (List ℕ) :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then [] else (if (i / 8) < 12 then (if (i / 8) < 10 then [] else (if (i / 8) < 11 then [] else b10g11 i)) else [])) else (if (i / 8) < 24 then [] else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then b10g24 i else []) else []) else [])))

def bucket (k : ℕ) (i : Fin 256) : List (List ℕ) :=
  match k with
  | 3 => b3 i.val
  | 4 => b4 i.val
  | 5 => b5 i.val
  | 6 => b6 i.val
  | 7 => b7 i.val
  | 8 => b8 i.val
  | 9 => b9 i.val
  | 10 => b10 i.val
  | _ => []

end PEqualNP.Outside.L_meta_55999_not_aux.Buckets

namespace PEqualNP.Outside.L_meta_55999_not_aux.Buckets

def a3g2 (i : ℕ) : ℕ :=
  (if i < 20 then 0 else (if i < 22 then (if i < 21 then 0 else 4) else 0))

def a3g9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then (if i < 73 then 3 else 0) else 0) else 0)

def a3g16 (i : ℕ) : ℕ :=
  (if i < 132 then 0 else (if i < 134 then (if i < 133 then 3 else 0) else 0))

def a3g22 (i : ℕ) : ℕ :=
  (if i < 180 then 0 else (if i < 182 then (if i < 181 then 1 else 0) else 0))

def a3g30 (i : ℕ) : ℕ :=
  (if i < 244 then (if i < 242 then (if i < 241 then 4 else 0) else 0) else 0)

def a3g31 (i : ℕ) : ℕ :=
  (if i < 252 then 0 else (if i < 254 then (if i < 253 then 4 else 0) else 0))

def a3 (i : ℕ) : ℕ :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then 0 else (if (i / 8) < 3 then a3g2 i else 0)) else 0) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then 0 else a3g9 i) else 0) else 0)) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then a3g16 i else 0) else 0) else (if (i / 8) < 22 then 0 else (if (i / 8) < 23 then a3g22 i else 0))) else (if (i / 8) < 28 then 0 else (if (i / 8) < 30 then 0 else (if (i / 8) < 31 then a3g30 i else a3g31 i)))))

def a4g0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 4 else 0) else 0) else (if i < 6 then (if i < 5 then 8 else 38) else (if i < 7 then 2 else 3)))

def a4g1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then 0 else (if i < 11 then 54 else 3)) else (if i < 14 then (if i < 13 then 1 else 0) else 0))

def a4g2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 2 else 0) else (if i < 19 then 5 else 3)) else (if i < 22 then (if i < 21 then 8 else 20) else (if i < 23 then 0 else 1)))

def a4g3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 0 else 2) else 0) else (if i < 30 then 0 else (if i < 31 then 3 else 0)))

def a4g4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 1 else 0) else (if i < 35 then 1 else 0)) else (if i < 38 then 0 else (if i < 39 then 1 else 132)))

def a4g5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 2 else 0) else (if i < 43 then 0 else 4)) else (if i < 46 then (if i < 45 then 16 else 16) else (if i < 47 then 0 else 1)))

def a4g6 (i : ℕ) : ℕ :=
  (if i < 52 then 0 else (if i < 54 then (if i < 53 then 52 else 64) else (if i < 55 then 16 else 0)))

def a4g7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 1 else 0) else 0) else (if i < 62 then (if i < 61 then 0 else 8) else (if i < 63 then 0 else 4)))

def a4g8 (i : ℕ) : ℕ :=
  (if i < 68 then (if i < 66 then (if i < 65 then 0 else 1) else (if i < 67 then 1408 else 9)) else (if i < 70 then (if i < 69 then 48 else 192) else (if i < 71 then 2 else 0)))

def a4g9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then 0 else (if i < 75 then 0 else 3)) else (if i < 78 then (if i < 77 then 2 else 0) else 0))

def a4g10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 7 else 0) else (if i < 83 then 148 else 0)) else (if i < 86 then (if i < 85 then 0 else 4) else (if i < 87 then 131 else 2)))

def a4g11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then (if i < 89 then 16 else 18) else (if i < 91 then 2 else 0)) else (if i < 94 then (if i < 93 then 2 else 3) else 0))

def a4g12 (i : ℕ) : ℕ :=
  (if i < 100 then (if i < 98 then 0 else (if i < 99 then 0 else 4)) else (if i < 102 then (if i < 101 then 0 else 1) else (if i < 103 then 0 else 20)))

def a4g13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then (if i < 105 then 2 else 0) else (if i < 107 then 0 else 1)) else (if i < 110 then (if i < 109 then 23 else 0) else (if i < 111 then 2 else 0)))

def a4g14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then 0 else (if i < 115 then 8 else 0)) else (if i < 118 then (if i < 117 then 33 else 0) else (if i < 119 then 65 else 1)))

def a4g15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 12 else 0) else (if i < 123 then 64 else 1)) else (if i < 126 then (if i < 125 then 0 else 3) else (if i < 127 then 2136 else 0)))

def a4g16 (i : ℕ) : ℕ :=
  (if i < 132 then (if i < 130 then 0 else (if i < 131 then 2 else 3)) else (if i < 134 then (if i < 133 then 16 else 0) else (if i < 135 then 3 else 1)))

def a4g17 (i : ℕ) : ℕ :=
  (if i < 140 then (if i < 138 then (if i < 137 then 37 else 26) else 0) else 0)

def a4g18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then 0 else (if i < 147 then 1 else 1)) else (if i < 150 then 0 else (if i < 151 then 8 else 0)))

def a4g19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 2 else 2) else (if i < 155 then 0 else 4)) else (if i < 158 then (if i < 157 then 81 else 224) else 0))

def a4g20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then (if i < 161 then 0 else 4) else (if i < 163 then 20 else 0)) else (if i < 166 then (if i < 165 then 9 else 0) else (if i < 167 then 8 else 12)))

def a4g21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 0 else 1) else (if i < 171 then 2 else 7)) else (if i < 174 then 0 else (if i < 175 then 0 else 5)))

def a4g22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then 0 else (if i < 179 then 0 else 22)) else 0)

def a4g23 (i : ℕ) : ℕ :=
  (if i < 188 then 0 else (if i < 190 then (if i < 189 then 8 else 0) else (if i < 191 then 226 else 0)))

def a4g24 (i : ℕ) : ℕ :=
  (if i < 196 then (if i < 194 then 0 else (if i < 195 then 0 else 1)) else (if i < 198 then 0 else (if i < 199 then 16 else 1)))

def a4g25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 1 else 2) else 0) else (if i < 206 then 0 else (if i < 207 then 0 else 1)))

def a4g26 (i : ℕ) : ℕ :=
  (if i < 212 then (if i < 210 then 0 else (if i < 211 then 3 else 0)) else (if i < 214 then 0 else (if i < 215 then 8 else 12)))

def a4g27 (i : ℕ) : ℕ :=
  (if i < 220 then (if i < 218 then 0 else (if i < 219 then 2 else 0)) else (if i < 222 then (if i < 221 then 0 else 12) else (if i < 223 then 44 else 0)))

def a4g28 (i : ℕ) : ℕ :=
  (if i < 228 then (if i < 226 then (if i < 225 then 4 else 0) else (if i < 227 then 0 else 1)) else (if i < 230 then 0 else (if i < 231 then 1 else 8)))

def a4g29 (i : ℕ) : ℕ :=
  (if i < 236 then (if i < 234 then (if i < 233 then 3 else 0) else 0) else (if i < 238 then (if i < 237 then 0 else 1) else (if i < 239 then 0 else 64)))

def a4g30 (i : ℕ) : ℕ :=
  (if i < 244 then (if i < 242 then (if i < 241 then 5184 else 0) else (if i < 243 then 816 else 3)) else (if i < 246 then (if i < 245 then 1 else 0) else 0))

def a4g31 (i : ℕ) : ℕ :=
  (if i < 252 then (if i < 250 then 0 else (if i < 251 then 256 else 0)) else (if i < 254 then (if i < 253 then 16 else 0) else 0))

def a4 (i : ℕ) : ℕ :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then a4g0 i else a4g1 i) else (if (i / 8) < 3 then a4g2 i else a4g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then a4g4 i else a4g5 i) else (if (i / 8) < 7 then a4g6 i else a4g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then a4g8 i else a4g9 i) else (if (i / 8) < 11 then a4g10 i else a4g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then a4g12 i else a4g13 i) else (if (i / 8) < 15 then a4g14 i else a4g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then a4g16 i else a4g17 i) else (if (i / 8) < 19 then a4g18 i else a4g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then a4g20 i else a4g21 i) else (if (i / 8) < 23 then a4g22 i else a4g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then a4g24 i else a4g25 i) else (if (i / 8) < 27 then a4g26 i else a4g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then a4g28 i else a4g29 i) else (if (i / 8) < 31 then a4g30 i else a4g31 i)))))

def a5g0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 18946 else 320) else (if i < 3 then 2383884 else 192)) else (if i < 6 then (if i < 5 then 165376 else 136) else (if i < 7 then 2080 else 295938)))

def a5g1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then (if i < 9 then 3656 else 802) else (if i < 11 then 28 else 212)) else (if i < 14 then (if i < 13 then 322 else 128) else (if i < 15 then 29705 else 6656)))

def a5g2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 494 else 1089) else (if i < 19 then 1312 else 1793)) else (if i < 22 then (if i < 21 then 201728 else 4610) else (if i < 23 then 384 else 22)))

def a5g3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 20482 else 98) else (if i < 27 then 3208 else 1704453)) else (if i < 30 then (if i < 29 then 16 else 40) else (if i < 31 then 72 else 163896)))

def a5g4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 46336 else 0) else (if i < 35 then 258 else 346)) else (if i < 38 then (if i < 37 then 128 else 2770) else (if i < 39 then 1122 else 80)))

def a5g5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 1312770 else 10) else (if i < 43 then 4 else 784)) else (if i < 46 then (if i < 45 then 82 else 0) else (if i < 47 then 675329 else 656)))

def a5g6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 84000 else 336) else (if i < 51 then 4130 else 104)) else (if i < 54 then (if i < 53 then 473 else 8) else (if i < 55 then 0 else 896)))

def a5g7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 219648 else 129) else (if i < 59 then 263520 else 896)) else (if i < 62 then (if i < 61 then 209320 else 4352) else (if i < 63 then 904 else 1344)))

def a5g8 (i : ℕ) : ℕ :=
  (if i < 68 then (if i < 66 then (if i < 65 then 318466 else 1) else (if i < 67 then 33824 else 9568)) else (if i < 70 then (if i < 69 then 5634 else 96) else (if i < 71 then 4640 else 32)))

def a5g9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then (if i < 73 then 912 else 515) else (if i < 75 then 64 else 1088)) else (if i < 78 then (if i < 77 then 66 else 4356) else (if i < 79 then 128 else 0)))

def a5g10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 6112 else 9237) else (if i < 83 then 44 else 13354)) else (if i < 86 then (if i < 85 then 99960982 else 672064) else (if i < 87 then 128 else 4)))

def a5g11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then (if i < 89 then 7296 else 546178) else (if i < 91 then 3880 else 192)) else (if i < 94 then (if i < 93 then 137474 else 716) else (if i < 95 then 2336 else 2832)))

def a5g12 (i : ℕ) : ℕ :=
  (if i < 100 then (if i < 98 then (if i < 97 then 1664 else 3680) else (if i < 99 then 21666 else 292)) else (if i < 102 then (if i < 101 then 1378 else 80) else (if i < 103 then 0 else 592)))

def a5g13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then (if i < 105 then 2160 else 1280) else (if i < 107 then 512 else 5896)) else (if i < 110 then (if i < 109 then 86048 else 513) else (if i < 111 then 1664 else 24)))

def a5g14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then (if i < 113 then 595 else 2560) else (if i < 115 then 12 else 148)) else (if i < 118 then (if i < 117 then 1292 else 3520) else (if i < 119 then 152832 else 11080)))

def a5g15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 12544 else 146) else (if i < 123 then 16385 else 92681)) else (if i < 126 then (if i < 125 then 44352 else 10260) else (if i < 127 then 274648 else 178)))

def a5g16 (i : ℕ) : ℕ :=
  (if i < 132 then (if i < 130 then (if i < 129 then 1376 else 12) else (if i < 131 then 132512 else 552)) else (if i < 134 then (if i < 133 then 531072 else 50264) else (if i < 135 then 0 else 7177)))

def a5g17 (i : ℕ) : ℕ :=
  (if i < 140 then (if i < 138 then (if i < 137 then 4 else 4) else (if i < 139 then 2 else 674)) else (if i < 142 then (if i < 141 then 0 else 20) else (if i < 143 then 332297 else 5768)))

def a5g18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then (if i < 145 then 32264 else 0) else (if i < 147 then 320 else 64)) else (if i < 150 then (if i < 149 then 21760 else 24) else (if i < 151 then 524 else 40)))

def a5g19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 8214576 else 1601) else (if i < 155 then 3073 else 66)) else (if i < 158 then (if i < 157 then 16737 else 2312704) else (if i < 159 then 75 else 2)))

def a5g20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then (if i < 161 then 21061664 else 198) else (if i < 163 then 24 else 12)) else (if i < 166 then (if i < 165 then 16712 else 4) else (if i < 167 then 29270 else 0)))

def a5g21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 56 else 84) else (if i < 171 then 12 else 6918)) else (if i < 174 then (if i < 173 then 32 else 1924) else (if i < 175 then 26 else 8)))

def a5g22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then (if i < 177 then 226525313 else 33152) else (if i < 179 then 3624 else 20480)) else (if i < 182 then (if i < 181 then 2 else 394) else (if i < 183 then 135544874 else 5653)))

def a5g23 (i : ℕ) : ℕ :=
  (if i < 188 then (if i < 186 then (if i < 185 then 280 else 12624) else (if i < 187 then 5504 else 2136)) else (if i < 190 then (if i < 189 then 384 else 784) else (if i < 191 then 9512 else 12)))

def a5g24 (i : ℕ) : ℕ :=
  (if i < 196 then (if i < 194 then (if i < 193 then 576 else 258) else (if i < 195 then 544 else 4)) else (if i < 198 then (if i < 197 then 3650 else 336) else (if i < 199 then 288 else 392)))

def a5g25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 177 else 310) else (if i < 203 then 160 else 32)) else (if i < 206 then (if i < 205 then 90153 else 2464) else (if i < 207 then 0 else 5208)))

def a5g26 (i : ℕ) : ℕ :=
  (if i < 212 then (if i < 210 then (if i < 209 then 237632 else 26) else (if i < 211 then 13376 else 896)) else (if i < 214 then (if i < 213 then 34066 else 101) else (if i < 215 then 4 else 353)))

def a5g27 (i : ℕ) : ℕ :=
  (if i < 220 then (if i < 218 then (if i < 217 then 1408386 else 88) else (if i < 219 then 0 else 133)) else (if i < 222 then (if i < 221 then 0 else 12) else (if i < 223 then 32 else 96)))

def a5g28 (i : ℕ) : ℕ :=
  (if i < 228 then (if i < 226 then (if i < 225 then 146816 else 448) else (if i < 227 then 66 else 578)) else (if i < 230 then (if i < 229 then 10 else 1) else (if i < 231 then 256 else 1)))

def a5g29 (i : ℕ) : ℕ :=
  (if i < 236 then (if i < 234 then (if i < 233 then 140 else 289) else (if i < 235 then 4384 else 320)) else (if i < 238 then (if i < 237 then 16 else 2196) else (if i < 239 then 9736 else 87040)))

def a5g30 (i : ℕ) : ℕ :=
  (if i < 244 then (if i < 242 then (if i < 241 then 79490 else 4) else (if i < 243 then 106496 else 354)) else (if i < 246 then (if i < 245 then 532 else 72) else (if i < 247 then 95900183 else 2050)))

def a5g31 (i : ℕ) : ℕ :=
  (if i < 252 then (if i < 250 then (if i < 249 then 2072 else 0) else (if i < 251 then 84488 else 132612)) else (if i < 254 then (if i < 253 then 10764549 else 516) else (if i < 255 then 32768 else 65569)))

def a5 (i : ℕ) : ℕ :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then a5g0 i else a5g1 i) else (if (i / 8) < 3 then a5g2 i else a5g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then a5g4 i else a5g5 i) else (if (i / 8) < 7 then a5g6 i else a5g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then a5g8 i else a5g9 i) else (if (i / 8) < 11 then a5g10 i else a5g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then a5g12 i else a5g13 i) else (if (i / 8) < 15 then a5g14 i else a5g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then a5g16 i else a5g17 i) else (if (i / 8) < 19 then a5g18 i else a5g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then a5g20 i else a5g21 i) else (if (i / 8) < 23 then a5g22 i else a5g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then a5g24 i else a5g25 i) else (if (i / 8) < 27 then a5g26 i else a5g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then a5g28 i else a5g29 i) else (if (i / 8) < 31 then a5g30 i else a5g31 i)))))

def a6g0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 22161937 else 1544) else (if i < 3 then 213038 else 131140)) else (if i < 6 then (if i < 5 then 4225 else 557138) else (if i < 7 then 18594 else 3529794135056)))

def a6g1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then (if i < 9 then 12320 else 212992) else (if i < 11 then 21762 else 88720)) else (if i < 14 then (if i < 13 then 21536 else 128) else (if i < 15 then 393360 else 766031368)))

def a6g2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 101 else 24) else (if i < 19 then 320 else 66320)) else (if i < 22 then (if i < 21 then 1507904 else 87040) else (if i < 23 then 360733189 else 1544)))

def a6g3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 143409192 else 1365) else (if i < 27 then 160 else 22347936)) else (if i < 30 then (if i < 29 then 901378 else 40) else (if i < 31 then 6144 else 0)))

def a6g4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 89948160 else 0) else (if i < 35 then 7296 else 3111)) else (if i < 38 then (if i < 37 then 1974544 else 12652) else (if i < 39 then 22016 else 22566)))

def a6g5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 94406720 else 214) else (if i < 43 then 554 else 1066)) else (if i < 46 then (if i < 45 then 65536 else 1161) else (if i < 47 then 352 else 2369)))

def a6g6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 43016 else 12288) else (if i < 51 then 34603648 else 2560)) else (if i < 54 then (if i < 53 then 82 else 4) else (if i < 55 then 458583888 else 540)))

def a6g7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 16390 else 308) else (if i < 59 then 208144402 else 56)) else (if i < 62 then (if i < 61 then 2092 else 1540) else (if i < 63 then 366416700928 else 2596)))

def a6g8 (i : ℕ) : ℕ :=
  (if i < 68 then (if i < 66 then (if i < 65 then 22012366916 else 111680291857) else (if i < 67 then 32897 else 33630212)) else (if i < 70 then (if i < 69 then 344192 else 330885) else (if i < 71 then 160 else 614465)))

def a6g9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then (if i < 73 then 2069 else 1441796) else (if i < 75 then 83970 else 114688)) else (if i < 78 then (if i < 77 then 186932 else 264960) else (if i < 79 then 5799936 else 874646792)))

def a6g10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 402 else 2738) else (if i < 83 then 139264 else 256)) else (if i < 86 then (if i < 85 then 5416 else 330272) else (if i < 87 then 21497926 else 2177)))

def a6g11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then (if i < 89 then 64 else 54276) else (if i < 91 then 476120 else 1026)) else (if i < 94 then (if i < 93 then 69653 else 3712) else (if i < 95 then 62624 else 1384592)))

def a6g12 (i : ℕ) : ℕ :=
  (if i < 100 then (if i < 98 then (if i < 97 then 4096 else 14057600) else (if i < 99 then 164424 else 4098)) else (if i < 102 then (if i < 101 then 228740562944 else 5570596) else (if i < 103 then 8 else 18)))

def a6g13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then (if i < 105 then 5633 else 1680) else (if i < 107 then 2256 else 162304)) else (if i < 110 then (if i < 109 then 354324 else 33456) else (if i < 111 then 20640 else 1003)))

def a6g14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then (if i < 113 then 626565892 else 4608) else (if i < 115 then 860304 else 75776)) else (if i < 118 then (if i < 117 then 344192 else 1352) else (if i < 119 then 72 else 592386)))

def a6g15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 128 else 21768) else (if i < 123 then 120873 else 8320)) else (if i < 126 then (if i < 125 then 11556 else 10240) else (if i < 127 then 122885 else 5638181)))

def a6g16 (i : ℕ) : ℕ :=
  (if i < 132 then (if i < 130 then (if i < 129 then 40 else 7184) else (if i < 131 then 53796 else 10496020)) else (if i < 134 then (if i < 133 then 292 else 75940) else (if i < 135 then 11837768 else 49673)))

def a6g17 (i : ℕ) : ℕ :=
  (if i < 140 then (if i < 138 then (if i < 137 then 34 else 50) else (if i < 139 then 321028 else 32824)) else (if i < 142 then (if i < 141 then 768 else 128) else (if i < 143 then 1409088 else 1210454272)))

def a6g18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then (if i < 145 then 864 else 7688) else (if i < 147 then 22315046 else 23040)) else (if i < 150 then (if i < 149 then 23624 else 57482) else (if i < 151 then 3670036 else 113)))

def a6g19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 68000 else 26664) else (if i < 155 then 1927429 else 2692)) else (if i < 158 then (if i < 157 then 1528844 else 54793) else (if i < 159 then 772 else 8)))

def a6g20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then (if i < 161 then 90240 else 393361) else (if i < 163 then 8 else 42)) else (if i < 166 then (if i < 165 then 2562 else 8960) else (if i < 167 then 68 else 6664)))

def a6g21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 18531 else 1824) else (if i < 171 then 2002 else 8320)) else (if i < 174 then (if i < 173 then 262144 else 88225) else (if i < 175 then 6070273 else 37908)))

def a6g22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then (if i < 177 then 8704 else 5696) else (if i < 179 then 2605 else 38)) else (if i < 182 then (if i < 181 then 3020423300 else 88080) else (if i < 183 then 6717767 else 350224)))

def a6g23 (i : ℕ) : ℕ :=
  (if i < 188 then (if i < 186 then (if i < 185 then 3473932 else 66066) else (if i < 187 then 81920 else 2097920)) else (if i < 190 then (if i < 189 then 5125 else 54436) else (if i < 191 then 592707674 else 666626)))

def a6g24 (i : ℕ) : ℕ :=
  (if i < 196 then (if i < 194 then (if i < 193 then 1024 else 3179137) else (if i < 195 then 884993 else 53282)) else (if i < 198 then (if i < 197 then 872608 else 5128) else (if i < 199 then 350208 else 11634344894923520)))

def a6g25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 4129 else 21497856) else (if i < 203 then 2501138 else 346062880)) else (if i < 206 then (if i < 205 then 75776 else 128) else (if i < 207 then 887336 else 5768212)))

def a6g26 (i : ℕ) : ℕ :=
  (if i < 212 then (if i < 210 then (if i < 209 then 20644 else 1836) else (if i < 211 then 13983793 else 11837712)) else (if i < 214 then (if i < 213 then 321 else 1579588) else (if i < 215 then 168 else 34635840)))

def a6g27 (i : ℕ) : ℕ :=
  (if i < 220 then (if i < 218 then (if i < 217 then 6853 else 6589089) else (if i < 219 then 225 else 18)) else (if i < 222 then (if i < 221 then 5552144 else 4554884) else (if i < 223 then 0 else 29401378)))

def a6g28 (i : ℕ) : ℕ :=
  (if i < 228 then (if i < 226 then (if i < 225 then 1312 else 152305732) else (if i < 227 then 74 else 1417)) else (if i < 230 then (if i < 229 then 3473544 else 34432) else (if i < 231 then 1282 else 329764)))

def a6g29 (i : ℕ) : ℕ :=
  (if i < 236 then (if i < 234 then (if i < 233 then 5914026752 else 84105) else (if i < 235 then 3072 else 2097192)) else (if i < 238 then (if i < 237 then 8390147 else 612480) else (if i < 239 then 25600 else 59396)))

def a6g30 (i : ℕ) : ℕ :=
  (if i < 244 then (if i < 242 then (if i < 241 then 90144 else 1284) else (if i < 243 then 9634 else 20)) else (if i < 246 then (if i < 245 then 1536 else 5412) else (if i < 247 then 4417 else 96)))

def a6g31 (i : ℕ) : ℕ :=
  (if i < 252 then (if i < 250 then (if i < 249 then 21762 else 12368) else (if i < 251 then 358612992 else 24624)) else (if i < 254 then (if i < 253 then 5725233168 else 4) else (if i < 255 then 99 else 46148704)))

def a6 (i : ℕ) : ℕ :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then a6g0 i else a6g1 i) else (if (i / 8) < 3 then a6g2 i else a6g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then a6g4 i else a6g5 i) else (if (i / 8) < 7 then a6g6 i else a6g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then a6g8 i else a6g9 i) else (if (i / 8) < 11 then a6g10 i else a6g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then a6g12 i else a6g13 i) else (if (i / 8) < 15 then a6g14 i else a6g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then a6g16 i else a6g17 i) else (if (i / 8) < 19 then a6g18 i else a6g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then a6g20 i else a6g21 i) else (if (i / 8) < 23 then a6g22 i else a6g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then a6g24 i else a6g25 i) else (if (i / 8) < 27 then a6g26 i else a6g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then a6g28 i else a6g29 i) else (if (i / 8) < 31 then a6g30 i else a6g31 i)))))

def a7g0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 14 else 77) else (if i < 3 then 0 else 2)) else (if i < 6 then (if i < 5 then 6 else 0) else (if i < 7 then 3 else 0)))

def a7g1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then (if i < 9 then 1963 else 44) else (if i < 11 then 164 else 896)) else (if i < 14 then (if i < 13 then 1565 else 17) else (if i < 15 then 32 else 202)))

def a7g2 (i : ℕ) : ℕ :=
  (if i < 20 then (if i < 18 then (if i < 17 then 24 else 73858) else (if i < 19 then 2 else 353)) else (if i < 22 then (if i < 21 then 21 else 84288) else (if i < 23 then 0 else 344322)))

def a7g3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 4 else 5) else (if i < 27 then 3 else 72)) else (if i < 30 then (if i < 29 then 100 else 5280) else (if i < 31 then 52 else 0)))

def a7g4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 263232 else 6) else (if i < 35 then 68 else 16)) else (if i < 38 then (if i < 37 then 0 else 4224) else (if i < 39 then 0 else 2)))

def a7g5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then (if i < 41 then 300 else 908) else (if i < 43 then 0 else 128)) else (if i < 46 then (if i < 45 then 1408 else 0) else (if i < 47 then 33 else 2049)))

def a7g6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 20482 else 8) else (if i < 51 then 0 else 2)) else (if i < 54 then (if i < 53 then 9 else 8) else (if i < 55 then 0 else 14)))

def a7g7 (i : ℕ) : ℕ :=
  (if i < 60 then (if i < 58 then (if i < 57 then 42 else 5) else (if i < 59 then 15 else 28)) else (if i < 62 then (if i < 61 then 4 else 16) else (if i < 63 then 0 else 24)))

def a7g8 (i : ℕ) : ℕ :=
  (if i < 68 then (if i < 66 then (if i < 65 then 68 else 0) else (if i < 67 then 32 else 896)) else (if i < 70 then (if i < 69 then 36 else 164) else (if i < 71 then 4 else 16)))

def a7g9 (i : ℕ) : ℕ :=
  (if i < 76 then (if i < 74 then (if i < 73 then 385 else 1) else (if i < 75 then 21 else 4)) else (if i < 78 then (if i < 77 then 2 else 256) else (if i < 79 then 2048 else 292)))

def a7g10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 6 else 80) else (if i < 83 then 172 else 64)) else (if i < 86 then (if i < 85 then 1 else 3460) else (if i < 87 then 352 else 44)))

def a7g11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then (if i < 89 then 6 else 0) else (if i < 91 then 0 else 8)) else (if i < 94 then (if i < 93 then 2 else 166) else (if i < 95 then 131 else 128)))

def a7g12 (i : ℕ) : ℕ :=
  (if i < 100 then (if i < 98 then (if i < 97 then 1 else 1) else (if i < 99 then 3 else 8)) else (if i < 102 then (if i < 101 then 3712 else 15384) else (if i < 103 then 267 else 200)))

def a7g13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then (if i < 105 then 16420 else 2) else (if i < 107 then 8 else 0)) else (if i < 110 then (if i < 109 then 1208 else 164) else (if i < 111 then 32 else 1152)))

def a7g14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then (if i < 113 then 384 else 32) else (if i < 115 then 2 else 512)) else (if i < 118 then (if i < 117 then 128 else 8) else (if i < 119 then 21504 else 66)))

def a7g15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 9 else 913) else (if i < 123 then 16 else 15360)) else (if i < 126 then (if i < 125 then 4 else 0) else (if i < 127 then 4 else 2)))

def a7g16 (i : ℕ) : ℕ :=
  (if i < 132 then (if i < 130 then (if i < 129 then 288 else 2579) else (if i < 131 then 37384 else 680)) else (if i < 134 then (if i < 133 then 2314 else 4) else (if i < 135 then 72 else 14929)))

def a7g17 (i : ℕ) : ℕ :=
  (if i < 140 then (if i < 138 then (if i < 137 then 0 else 64) else (if i < 139 then 783 else 52)) else (if i < 142 then (if i < 141 then 73 else 1) else (if i < 143 then 6 else 109104)))

def a7g18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then (if i < 145 then 16 else 0) else (if i < 147 then 36 else 2192)) else (if i < 150 then (if i < 149 then 6 else 3) else (if i < 151 then 2092 else 0)))

def a7g19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 132 else 4) else (if i < 155 then 64 else 1)) else (if i < 158 then (if i < 157 then 5 else 32) else (if i < 159 then 64 else 1)))

def a7g20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then (if i < 161 then 4 else 8) else (if i < 163 then 17 else 4)) else (if i < 166 then (if i < 165 then 1288 else 1) else (if i < 167 then 8256 else 6)))

def a7g21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 80 else 0) else (if i < 171 then 0 else 8)) else (if i < 174 then (if i < 173 then 540736 else 0) else 0))

def a7g22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then (if i < 177 then 256 else 0) else (if i < 179 then 0 else 5185)) else (if i < 182 then (if i < 181 then 8 else 1) else (if i < 183 then 2112 else 64)))

def a7g23 (i : ℕ) : ℕ :=
  (if i < 188 then (if i < 186 then (if i < 185 then 2 else 2) else (if i < 187 then 1042 else 2)) else (if i < 190 then (if i < 189 then 8 else 152066) else (if i < 191 then 2 else 144)))

def a7g24 (i : ℕ) : ℕ :=
  (if i < 196 then (if i < 194 then (if i < 193 then 28 else 13) else (if i < 195 then 8 else 1048)) else (if i < 198 then (if i < 197 then 4 else 0) else (if i < 199 then 176 else 24768)))

def a7g25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 26 else 132356) else (if i < 203 then 52 else 210)) else (if i < 206 then (if i < 205 then 25 else 136) else (if i < 207 then 192 else 1794)))

def a7g26 (i : ℕ) : ℕ :=
  (if i < 212 then (if i < 210 then 0 else (if i < 211 then 96 else 128)) else (if i < 214 then (if i < 213 then 8 else 11520) else (if i < 215 then 12 else 2)))

def a7g27 (i : ℕ) : ℕ :=
  (if i < 220 then (if i < 218 then (if i < 217 then 136 else 193) else (if i < 219 then 44 else 24)) else (if i < 222 then (if i < 221 then 192 else 203) else (if i < 223 then 964 else 10536)))

def a7g28 (i : ℕ) : ℕ :=
  (if i < 228 then (if i < 226 then (if i < 225 then 9 else 2) else (if i < 227 then 4 else 10)) else (if i < 230 then (if i < 229 then 9 else 27380) else (if i < 231 then 1264 else 0)))

def a7g29 (i : ℕ) : ℕ :=
  (if i < 236 then (if i < 234 then (if i < 233 then 16 else 1702) else (if i < 235 then 46 else 10)) else (if i < 238 then (if i < 237 then 930 else 576) else (if i < 239 then 32 else 320)))

def a7g30 (i : ℕ) : ℕ :=
  (if i < 244 then (if i < 242 then (if i < 241 then 27 else 128) else (if i < 243 then 0 else 12)) else (if i < 246 then (if i < 245 then 8 else 34) else (if i < 247 then 0 else 4)))

def a7g31 (i : ℕ) : ℕ :=
  (if i < 252 then (if i < 250 then (if i < 249 then 4 else 8) else (if i < 251 then 389 else 30984)) else (if i < 254 then (if i < 253 then 128 else 4) else (if i < 255 then 20 else 1421)))

def a7 (i : ℕ) : ℕ :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then a7g0 i else a7g1 i) else (if (i / 8) < 3 then a7g2 i else a7g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then a7g4 i else a7g5 i) else (if (i / 8) < 7 then a7g6 i else a7g7 i))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then a7g8 i else a7g9 i) else (if (i / 8) < 11 then a7g10 i else a7g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then a7g12 i else a7g13 i) else (if (i / 8) < 15 then a7g14 i else a7g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then a7g16 i else a7g17 i) else (if (i / 8) < 19 then a7g18 i else a7g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then a7g20 i else a7g21 i) else (if (i / 8) < 23 then a7g22 i else a7g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then a7g24 i else a7g25 i) else (if (i / 8) < 27 then a7g26 i else a7g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then a7g28 i else a7g29 i) else (if (i / 8) < 31 then a7g30 i else a7g31 i)))))

def a8g0 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then 0 else (if i < 3 then 1 else 0)) else (if i < 6 then (if i < 5 then 0 else 2) else (if i < 7 then 0 else 1)))

def a8g1 (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 10 then 0 else (if i < 11 then 0 else 2)) else (if i < 14 then (if i < 13 then 3 else 0) else 0))

def a8g2 (i : ℕ) : ℕ :=
  (if i < 20 then 0 else (if i < 22 then 0 else (if i < 23 then 0 else 3)))

def a8g3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then 0 else (if i < 27 then 0 else 11)) else (if i < 30 then 0 else (if i < 31 then 1 else 110)))

def a8g4 (i : ℕ) : ℕ :=
  (if i < 36 then (if i < 34 then (if i < 33 then 0 else 1) else 0) else (if i < 38 then (if i < 37 then 0 else 5) else (if i < 39 then 1 else 2)))

def a8g5 (i : ℕ) : ℕ :=
  (if i < 44 then (if i < 42 then 0 else (if i < 43 then 1 else 0)) else 0)

def a8g6 (i : ℕ) : ℕ :=
  (if i < 52 then (if i < 50 then (if i < 49 then 4 else 0) else (if i < 51 then 32 else 0)) else 0)

def a8g9 (i : ℕ) : ℕ :=
  (if i < 76 then 0 else (if i < 78 then 0 else (if i < 79 then 4 else 1)))

def a8g10 (i : ℕ) : ℕ :=
  (if i < 84 then (if i < 82 then (if i < 81 then 0 else 1) else 0) else (if i < 86 then 0 else (if i < 87 then 2 else 0)))

def a8g11 (i : ℕ) : ℕ :=
  (if i < 92 then 0 else (if i < 94 then 0 else (if i < 95 then 1 else 0)))

def a8g12 (i : ℕ) : ℕ :=
  (if i < 100 then 0 else (if i < 102 then (if i < 101 then 2 else 2) else (if i < 103 then 4 else 0)))

def a8g13 (i : ℕ) : ℕ :=
  (if i < 108 then (if i < 106 then 0 else (if i < 107 then 19 else 0)) else (if i < 110 then (if i < 109 then 0 else 2) else 0))

def a8g14 (i : ℕ) : ℕ :=
  (if i < 116 then (if i < 114 then 0 else (if i < 115 then 0 else 1)) else 0)

def a8g15 (i : ℕ) : ℕ :=
  (if i < 124 then (if i < 122 then (if i < 121 then 0 else 2) else 0) else (if i < 126 then (if i < 125 then 0 else 2) else 0))

def a8g16 (i : ℕ) : ℕ :=
  (if i < 132 then 0 else (if i < 134 then (if i < 133 then 2 else 3) else 0))

def a8g18 (i : ℕ) : ℕ :=
  (if i < 148 then (if i < 146 then (if i < 145 then 3 else 0) else (if i < 147 then 0 else 2)) else (if i < 150 then (if i < 149 then 11 else 0) else (if i < 151 then 0 else 1)))

def a8g19 (i : ℕ) : ℕ :=
  (if i < 156 then (if i < 154 then (if i < 153 then 2 else 0) else 0) else (if i < 158 then 0 else (if i < 159 then 1 else 16)))

def a8g20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then 0 else (if i < 163 then 8 else 0)) else (if i < 166 then (if i < 165 then 1 else 0) else (if i < 167 then 5 else 0)))

def a8g21 (i : ℕ) : ℕ :=
  (if i < 172 then 0 else (if i < 174 then (if i < 173 then 4 else 1) else 0))

def a8g22 (i : ℕ) : ℕ :=
  (if i < 180 then (if i < 178 then 0 else (if i < 179 then 1 else 0)) else 0)

def a8g23 (i : ℕ) : ℕ :=
  (if i < 188 then (if i < 186 then 0 else (if i < 187 then 2 else 0)) else 0)

def a8g24 (i : ℕ) : ℕ :=
  (if i < 196 then 0 else (if i < 198 then (if i < 197 then 2 else 0) else (if i < 199 then 0 else 1152)))

def a8g25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then (if i < 201 then 0 else 1) else (if i < 203 then 1 else 0)) else 0)

def a8g26 (i : ℕ) : ℕ :=
  (if i < 212 then 0 else (if i < 214 then 0 else (if i < 215 then 1 else 0)))

def a8g27 (i : ℕ) : ℕ :=
  (if i < 220 then 0 else (if i < 222 then (if i < 221 then 0 else 2) else (if i < 223 then 2 else 0)))

def a8g28 (i : ℕ) : ℕ :=
  (if i < 228 then 0 else (if i < 230 then 0 else (if i < 231 then 3 else 0)))

def a8g29 (i : ℕ) : ℕ :=
  (if i < 236 then 0 else (if i < 238 then (if i < 237 then 0 else 2) else (if i < 239 then 2 else 0)))

def a8g31 (i : ℕ) : ℕ :=
  (if i < 252 then 0 else (if i < 254 then (if i < 253 then 2 else 12) else 0))

def a8 (i : ℕ) : ℕ :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then (if (i / 8) < 1 then a8g0 i else a8g1 i) else (if (i / 8) < 3 then a8g2 i else a8g3 i)) else (if (i / 8) < 6 then (if (i / 8) < 5 then a8g4 i else a8g5 i) else (if (i / 8) < 7 then a8g6 i else 0))) else (if (i / 8) < 12 then (if (i / 8) < 10 then (if (i / 8) < 9 then 0 else a8g9 i) else (if (i / 8) < 11 then a8g10 i else a8g11 i)) else (if (i / 8) < 14 then (if (i / 8) < 13 then a8g12 i else a8g13 i) else (if (i / 8) < 15 then a8g14 i else a8g15 i)))) else (if (i / 8) < 24 then (if (i / 8) < 20 then (if (i / 8) < 18 then (if (i / 8) < 17 then a8g16 i else 0) else (if (i / 8) < 19 then a8g18 i else a8g19 i)) else (if (i / 8) < 22 then (if (i / 8) < 21 then a8g20 i else a8g21 i) else (if (i / 8) < 23 then a8g22 i else a8g23 i))) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then a8g24 i else a8g25 i) else (if (i / 8) < 27 then a8g26 i else a8g27 i)) else (if (i / 8) < 30 then (if (i / 8) < 29 then a8g28 i else a8g29 i) else (if (i / 8) < 31 then 0 else a8g31 i)))))

def a9g3 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 26 then (if i < 25 then 3 else 0) else 0) else (if i < 30 then (if i < 29 then 2 else 0) else 0))

def a9g11 (i : ℕ) : ℕ :=
  (if i < 92 then (if i < 90 then 0 else (if i < 91 then 0 else 1)) else 0)

def a9g20 (i : ℕ) : ℕ :=
  (if i < 164 then (if i < 162 then 0 else (if i < 163 then 0 else 2)) else 0)

def a9g21 (i : ℕ) : ℕ :=
  (if i < 172 then (if i < 170 then (if i < 169 then 0 else 1) else 0) else (if i < 174 then 0 else (if i < 175 then 1 else 0)))

def a9g25 (i : ℕ) : ℕ :=
  (if i < 204 then (if i < 202 then 0 else (if i < 203 then 2 else 0)) else 0)

def a9g26 (i : ℕ) : ℕ :=
  (if i < 212 then 0 else (if i < 214 then (if i < 213 then 1 else 0) else 0))

def a9g29 (i : ℕ) : ℕ :=
  (if i < 236 then 0 else (if i < 238 then 0 else (if i < 239 then 2 else 0)))

def a9 (i : ℕ) : ℕ :=
  (if (i / 8) < 16 then (if (i / 8) < 8 then (if (i / 8) < 4 then (if (i / 8) < 2 then 0 else (if (i / 8) < 3 then 0 else a9g3 i)) else 0) else (if (i / 8) < 12 then (if (i / 8) < 10 then 0 else (if (i / 8) < 11 then 0 else a9g11 i)) else 0)) else (if (i / 8) < 24 then (if (i / 8) < 20 then 0 else (if (i / 8) < 22 then (if (i / 8) < 21 then a9g20 i else a9g21 i) else 0)) else (if (i / 8) < 28 then (if (i / 8) < 26 then (if (i / 8) < 25 then 0 else a9g25 i) else (if (i / 8) < 27 then a9g26 i else 0)) else (if (i / 8) < 30 then (if (i / 8) < 29 then 0 else a9g29 i) else 0))))

def a10 (i : ℕ) : ℕ :=
  0

def tagCode (k : ℕ) (i : Fin 256) : ℕ :=
  match k with
  | 3 => a3 i.val
  | 4 => a4 i.val
  | 5 => a5 i.val
  | 6 => a6 i.val
  | 7 => a7 i.val
  | 8 => a8 i.val
  | 9 => a9 i.val
  | 10 => a10 i.val
  | _ => 0

def unpackTags : ℕ → ℕ → List (Fin 4)
  | 0, _ => []
  | n+1, bits => ⟨bits % 4, Nat.mod_lt _ (by decide)⟩ :: unpackTags n (bits >>> 2)

def tagBucket (k : ℕ) (i : Fin 256) : List (Fin 4) := unpackTags (bucket k i).length (tagCode k i)

def keepReps : List (List ℕ) → ℕ → List (List ℕ)
  | [], _ => []
  | s :: rest, bits =>
    let tail := keepReps rest (bits >>> 2)
    if bits % 4 = 0 then s :: tail else tail

def repBucket (k : ℕ) (i : Fin 256) : List (List ℕ) := keepReps (bucket k i) (tagCode k i)

end PEqualNP.Outside.L_meta_55999_not_aux.Buckets

namespace PEqualNP.Outside.L_meta_55999_not_aux
open PEqualNP.Outside.L_meta_55999_not_aux.Search
open PEqualNP.Outside.L_meta_55999_not_aux.Four
def verifyOne (k : ℕ) (i : Fin 256) : Bool :=
  coverBucket Buckets.repBucket (k+1) (Buckets.bucket (k+1) i) (Buckets.tagBucket (k+1) i) &&
  (Buckets.repBucket (k+1) i).all (checkNode 32767 4913 Buckets.bucket packedBasic projectionCheckFast k)

def checkBlock (k b : ℕ) : Bool :=
  (List.range 16).all (fun m => verifyOne k ⟨(16 * b + m) % 256, Nat.mod_lt _ (by decide)⟩)

theorem block0 (b : ℕ) (_ : b < 16) : checkBlock 0 b = true := by rfl

theorem block1 (b : ℕ) (_ : b < 16) : checkBlock 1 b = true := by rfl

set_option maxRecDepth 100000 in
theorem c2z0 : checkBlock 2 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z1 : checkBlock 2 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z2 : checkBlock 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z3 : checkBlock 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z4 : checkBlock 2 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z5 : checkBlock 2 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z6 : checkBlock 2 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z7 : checkBlock 2 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z8 : checkBlock 2 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z9 : checkBlock 2 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z10 : checkBlock 2 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z11 : checkBlock 2 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z12 : checkBlock 2 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z13 : checkBlock 2 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z14 : checkBlock 2 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2z15 : checkBlock 2 15 = true := by decide +kernel

theorem block2 (b : ℕ) (h : b < 16) : checkBlock 2 b = true := by
  interval_cases b
  · exact c2z0
  · exact c2z1
  · exact c2z2
  · exact c2z3
  · exact c2z4
  · exact c2z5
  · exact c2z6
  · exact c2z7
  · exact c2z8
  · exact c2z9
  · exact c2z10
  · exact c2z11
  · exact c2z12
  · exact c2z13
  · exact c2z14
  · exact c2z15

set_option maxRecDepth 100000 in
theorem c3z0 : checkBlock 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z1 : checkBlock 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z2 : checkBlock 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z3 : checkBlock 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z4 : checkBlock 3 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z5 : checkBlock 3 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z6 : checkBlock 3 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z7 : checkBlock 3 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z8 : checkBlock 3 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z9 : checkBlock 3 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z10 : checkBlock 3 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z11 : checkBlock 3 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z12 : checkBlock 3 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z13 : checkBlock 3 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z14 : checkBlock 3 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3z15 : checkBlock 3 15 = true := by decide +kernel

theorem block3 (b : ℕ) (h : b < 16) : checkBlock 3 b = true := by
  interval_cases b
  · exact c3z0
  · exact c3z1
  · exact c3z2
  · exact c3z3
  · exact c3z4
  · exact c3z5
  · exact c3z6
  · exact c3z7
  · exact c3z8
  · exact c3z9
  · exact c3z10
  · exact c3z11
  · exact c3z12
  · exact c3z13
  · exact c3z14
  · exact c3z15

set_option maxRecDepth 100000 in
theorem c4z0 : checkBlock 4 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z1 : checkBlock 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z2 : checkBlock 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z3 : checkBlock 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z4 : checkBlock 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z5 : checkBlock 4 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z6 : checkBlock 4 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z7 : checkBlock 4 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z8 : checkBlock 4 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z9 : checkBlock 4 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z10 : checkBlock 4 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z11 : checkBlock 4 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z12 : checkBlock 4 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z13 : checkBlock 4 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z14 : checkBlock 4 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4z15 : checkBlock 4 15 = true := by decide +kernel

theorem block4 (b : ℕ) (h : b < 16) : checkBlock 4 b = true := by
  interval_cases b
  · exact c4z0
  · exact c4z1
  · exact c4z2
  · exact c4z3
  · exact c4z4
  · exact c4z5
  · exact c4z6
  · exact c4z7
  · exact c4z8
  · exact c4z9
  · exact c4z10
  · exact c4z11
  · exact c4z12
  · exact c4z13
  · exact c4z14
  · exact c4z15

set_option maxRecDepth 100000 in
theorem c5z0 : checkBlock 5 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z1 : checkBlock 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z2 : checkBlock 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z3 : checkBlock 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z4 : checkBlock 5 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z5 : checkBlock 5 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z6 : checkBlock 5 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z7 : checkBlock 5 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z8 : checkBlock 5 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z9 : checkBlock 5 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z10 : checkBlock 5 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z11 : checkBlock 5 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z12 : checkBlock 5 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z13 : checkBlock 5 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z14 : checkBlock 5 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5z15 : checkBlock 5 15 = true := by decide +kernel

theorem block5 (b : ℕ) (h : b < 16) : checkBlock 5 b = true := by
  interval_cases b
  · exact c5z0
  · exact c5z1
  · exact c5z2
  · exact c5z3
  · exact c5z4
  · exact c5z5
  · exact c5z6
  · exact c5z7
  · exact c5z8
  · exact c5z9
  · exact c5z10
  · exact c5z11
  · exact c5z12
  · exact c5z13
  · exact c5z14
  · exact c5z15

set_option maxRecDepth 100000 in
theorem c6z0 : checkBlock 6 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z1 : checkBlock 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z2 : checkBlock 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z3 : checkBlock 6 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z4 : checkBlock 6 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z5 : checkBlock 6 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z6 : checkBlock 6 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z7 : checkBlock 6 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z8 : checkBlock 6 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z9 : checkBlock 6 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z10 : checkBlock 6 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z11 : checkBlock 6 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z12 : checkBlock 6 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z13 : checkBlock 6 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z14 : checkBlock 6 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6z15 : checkBlock 6 15 = true := by decide +kernel

theorem block6 (b : ℕ) (h : b < 16) : checkBlock 6 b = true := by
  interval_cases b
  · exact c6z0
  · exact c6z1
  · exact c6z2
  · exact c6z3
  · exact c6z4
  · exact c6z5
  · exact c6z6
  · exact c6z7
  · exact c6z8
  · exact c6z9
  · exact c6z10
  · exact c6z11
  · exact c6z12
  · exact c6z13
  · exact c6z14
  · exact c6z15

set_option maxRecDepth 100000 in
theorem c7z0 : checkBlock 7 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z1 : checkBlock 7 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z2 : checkBlock 7 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z3 : checkBlock 7 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z4 : checkBlock 7 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z5 : checkBlock 7 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z6 : checkBlock 7 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z7 : checkBlock 7 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z8 : checkBlock 7 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z9 : checkBlock 7 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z10 : checkBlock 7 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z11 : checkBlock 7 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z12 : checkBlock 7 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z13 : checkBlock 7 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z14 : checkBlock 7 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7z15 : checkBlock 7 15 = true := by decide +kernel

theorem block7 (b : ℕ) (h : b < 16) : checkBlock 7 b = true := by
  interval_cases b
  · exact c7z0
  · exact c7z1
  · exact c7z2
  · exact c7z3
  · exact c7z4
  · exact c7z5
  · exact c7z6
  · exact c7z7
  · exact c7z8
  · exact c7z9
  · exact c7z10
  · exact c7z11
  · exact c7z12
  · exact c7z13
  · exact c7z14
  · exact c7z15

set_option maxRecDepth 100000 in
theorem c8z0 : checkBlock 8 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z1 : checkBlock 8 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z2 : checkBlock 8 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z3 : checkBlock 8 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z4 : checkBlock 8 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z5 : checkBlock 8 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z6 : checkBlock 8 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z7 : checkBlock 8 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z8 : checkBlock 8 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z9 : checkBlock 8 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z10 : checkBlock 8 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z11 : checkBlock 8 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z12 : checkBlock 8 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z13 : checkBlock 8 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z14 : checkBlock 8 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8z15 : checkBlock 8 15 = true := by decide +kernel

theorem block8 (b : ℕ) (h : b < 16) : checkBlock 8 b = true := by
  interval_cases b
  · exact c8z0
  · exact c8z1
  · exact c8z2
  · exact c8z3
  · exact c8z4
  · exact c8z5
  · exact c8z6
  · exact c8z7
  · exact c8z8
  · exact c8z9
  · exact c8z10
  · exact c8z11
  · exact c8z12
  · exact c8z13
  · exact c8z14
  · exact c8z15

set_option maxRecDepth 100000 in
theorem c9z0 : checkBlock 9 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z1 : checkBlock 9 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z2 : checkBlock 9 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z3 : checkBlock 9 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z4 : checkBlock 9 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z5 : checkBlock 9 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z6 : checkBlock 9 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z7 : checkBlock 9 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z8 : checkBlock 9 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z9 : checkBlock 9 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z10 : checkBlock 9 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z11 : checkBlock 9 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z12 : checkBlock 9 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z13 : checkBlock 9 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z14 : checkBlock 9 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9z15 : checkBlock 9 15 = true := by decide +kernel

theorem block9 (b : ℕ) (h : b < 16) : checkBlock 9 b = true := by
  interval_cases b
  · exact c9z0
  · exact c9z1
  · exact c9z2
  · exact c9z3
  · exact c9z4
  · exact c9z5
  · exact c9z6
  · exact c9z7
  · exact c9z8
  · exact c9z9
  · exact c9z10
  · exact c9z11
  · exact c9z12
  · exact c9z13
  · exact c9z14
  · exact c9z15

theorem allSteps (k : ℕ) (hk : k < 10) (i : Fin 256) : verifyOne k i = true := by
  have hb : i.val / 16 < 16 := by omega
  have hg : checkBlock k (i.val / 16) = true := by
    interval_cases k
    · exact block0 _ hb
    · exact block1 _ hb
    · exact block2 _ hb
    · exact block3 _ hb
    · exact block4 _ hb
    · exact block5 _ hb
    · exact block6 _ hb
    · exact block7 _ hb
    · exact block8 _ hb
    · exact block9 _ hb
  have h := List.all_eq_true.mp hg (i.val % 16) (List.mem_range.mpr (by omega))
  have e : (⟨(16 * (i.val / 16) + i.val % 16) % 256, Nat.mod_lt _ (by decide)⟩ : Fin 256) = i := by
    ext
    change (16 * (i.val / 16) + i.val % 16) % 256 = i.val
    omega
  simpa only [e] using h
end PEqualNP.Outside.L_meta_55999_not_aux

namespace PEqualNP.Outside.L_meta_55999_not_aux
open PEqualNP.Outside.L_meta_55999_not_aux.Search
open PEqualNP.Outside.L_meta_55999_not_aux.Four
theorem fiveNo : ¬ build bop (uop 32767) 4913 10 rawFive := by
  let start : List ℕ := [31,482,3652,13448,26896,0,32767]
  have hn : start.Nodup := by decide +kernel
  have eq : start.toFinset = rawFive := by decide +kernel
  rw [← eq]
  exact rootDeniesSym (K := 10) Buckets.bucket Buckets.repBucket Buckets.tagBucket packedBasic projectionCheckFast start hn
    packedBasic_sound live5_fast_sound (by intro i; rfl)
    (fun k hk i => (Bool.and_eq_true_iff.mp (allSteps k hk i)).1)
    (fun k hk i => (Bool.and_eq_true_iff.mp (allSteps k hk i)).2) (by decide +kernel)
end PEqualNP.Outside.L_meta_55999_not_aux

open PEqualNP.Outside.L_meta_55999_not_aux

theorem PEqualNP.Outside.L_meta_55999_not : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682279 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  intro h
  exact fiveNo (fiveToBuild (dropVertexZero h))
