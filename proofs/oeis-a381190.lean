import OMAStatements.S_oeis_a381190
import Mathlib

/-! Proof outline: minimal dominating sets are the dominating sets whose members all have private
neighbours. A connected minimal dominating set contains exactly one apex (both apices force every
cycle vertex out of the set; no apex confines the set to three consecutive cycle vertices, which
cannot dominate the cycle for n >= 3). With the apex fixed, the set contains exactly one cycle vertex
of the other parity, and the remaining choices form a binary word on the n cycle vertices of the apex
parity with local constraints. Rotating the word shows that every position of the odd vertex gives
the same count, so a(n) = 2 n g(n), where g(n) counts the words by a transfer argument and satisfies
the Padovan recurrence g(n) = g(n-2) + g(n-3); the generating function follows. -/

namespace OMA.Helpers_a381190
open OMA.S_oeis_a381190 Finset

/-! ### Cycle arithmetic -/

lemma mod_succ {m x : ℕ} (hx : x < m) : (x + 1) % m = if x + 1 = m then 0 else x + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- the next cycle vertex -/
def sc {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- the previous cycle vertex -/
def pd {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(i.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by have := i.isLt; omega)⟩

lemma sc_val {n : ℕ} (i : Fin (2 * n)) : (sc i).val = if i.val + 1 = 2 * n then 0 else i.val + 1 :=
  mod_succ i.isLt

lemma pd_val {n : ℕ} (i : Fin (2 * n)) : (pd i).val = if i.val = 0 then 2 * n - 1 else i.val - 1 := by
  unfold pd
  simp only
  split_ifs with h
  · rw [h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show i.val + 2 * n - 1 = (i.val - 1) + 2 * n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

lemma sc_pd {n : ℕ} (i : Fin (2 * n)) : sc (pd i) = i := by
  apply Fin.ext; rw [sc_val, pd_val]; have := i.isLt; split_ifs <;> omega

lemma pd_sc {n : ℕ} (i : Fin (2 * n)) : pd (sc i) = i := by
  apply Fin.ext
  have h1 := i.isLt
  have h2 := sc_val i
  rw [pd_val]
  by_cases h : i.val + 1 = 2 * n
  · rw [if_pos h] at h2; rw [if_pos h2]; omega
  · rw [if_neg h] at h2; rw [if_neg (by omega), h2]; omega

lemma sc_par {n : ℕ} (i : Fin (2 * n)) : (sc i).val % 2 ≠ i.val % 2 := by
  rw [sc_val]; have := i.isLt; split_ifs <;> omega

lemma pd_par {n : ℕ} (i : Fin (2 * n)) : (pd i).val % 2 ≠ i.val % 2 := by
  rw [pd_val]; have := i.isLt; split_ifs <;> omega

lemma sc_ne_pd {n : ℕ} (hn : 3 ≤ n) (i : Fin (2 * n)) : sc i ≠ pd i := by
  intro h; have h2 := congrArg Fin.val h; rw [sc_val, pd_val] at h2; have h3 := i.isLt
  split_ifs at h2 <;> omega

lemma sc_ne {n : ℕ} (i : Fin (2 * n)) : sc i ≠ i := by
  intro h; have h2 := congrArg Fin.val h; rw [sc_val] at h2; split_ifs at h2 <;> omega

lemma pd_ne {n : ℕ} (i : Fin (2 * n)) : pd i ≠ i := by
  intro h; have h2 := congrArg Fin.val h; rw [pd_val] at h2; have h3 := i.isLt
  split_ifs at h2 <;> omega

/-! ### Adjacency -/

lemma adj_ll {n : ℕ} (i j : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inl j) ↔ j = sc i ∨ j = pd i := by
  show (i.val + 1) % (2 * n) = j.val ∨ (j.val + 1) % (2 * n) = i.val ↔ _
  rw [mod_succ i.isLt, mod_succ j.isLt, Fin.ext_iff, Fin.ext_iff, sc_val, pd_val]
  have := i.isLt; have := j.isLt
  constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

lemma adj_lr {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : Adj (Sum.inl i : V n) (Sum.inr b) ↔ i.val % 2 = b.val :=
  Iff.rfl

lemma adj_rl {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : Adj (Sum.inr b : V n) (Sum.inl i) ↔ i.val % 2 = b.val :=
  Iff.rfl

lemma adj_rr {n : ℕ} (b c : Fin 2) : ¬ Adj (Sum.inr b : V n) (Sum.inr c) := fun h => h

lemma adj_symm {n : ℕ} {u v : V n} (h : Adj u v) : Adj v u := by
  rcases u with i | b <;> rcases v with j | c
  · rw [adj_ll] at h ⊢
    rcases h with rfl | rfl
    · right; rw [pd_sc]
    · left; rw [sc_pd]
  · exact h
  · exact h
  · exact absurd h (adj_rr b c)

lemma adj_sc {n : ℕ} (i : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inl (sc i)) := (adj_ll _ _).mpr (Or.inl rfl)

lemma adj_pd {n : ℕ} (i : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inl (pd i)) := (adj_ll _ _).mpr (Or.inr rfl)

/-- the apex adjacent to cycle vertex `i` -/
def apx {n : ℕ} (i : Fin (2 * n)) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩

lemma adj_apx {n : ℕ} (i : Fin (2 * n)) : Adj (Sum.inl i : V n) (Sum.inr (apx i)) := rfl

/-- the other apex -/
def oth (b : Fin 2) : Fin 2 := ⟨1 - b.val, by omega⟩

lemma oth_ne (b : Fin 2) : oth b ≠ b := by
  intro h; have := congrArg Fin.val h; simp [oth] at this; omega

lemma fin2_cases (b c : Fin 2) : c = b ∨ c = oth b := by
  rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
  simp only [oth, Fin.mk.injEq]; omega

lemma apx_sc {n : ℕ} (i : Fin (2 * n)) : apx (sc i) = oth (apx i) := by
  apply Fin.ext; simp only [apx, oth]; have := sc_par i; omega

lemma apx_pd {n : ℕ} (i : Fin (2 * n)) : apx (pd i) = oth (apx i) := by
  apply Fin.ext; simp only [apx, oth]; have := pd_par i; omega

lemma adj_lr' {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : Adj (Sum.inl i : V n) (Sum.inr b) ↔ apx i = b := by
  rw [adj_lr, Fin.ext_iff]; rfl

/-- every neighbour of a cycle vertex -/
lemma nbrs_l {n : ℕ} (i : Fin (2 * n)) (u : V n) (h : Adj u (Sum.inl i)) :
    u = Sum.inl (sc i) ∨ u = Sum.inl (pd i) ∨ u = Sum.inr (apx i) := by
  rcases u with j | b
  · have h' := (adj_ll i j).mp (adj_symm h)
    rcases h' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · have h' := (adj_lr' i b).mp (adj_symm h)
    subst h'; exact Or.inr (Or.inr rfl)

/-! ### Minimal dominating sets via private neighbours -/

def nb {n : ℕ} (u w : V n) : Prop := w = u ∨ Adj w u

lemma minimal_iff {n : ℕ} (S : Finset (V n)) : MinimalDominating S ↔
    Dominating S ∧ ∀ v ∈ S, ∃ u, nb v u ∧ ∀ w, nb u w → w ∈ S → w = v := by
  unfold MinimalDominating
  constructor
  · rintro ⟨hD, hM⟩
    refine ⟨hD, fun v hv => ?_⟩
    have hT := hM (S.erase v) (Finset.mem_ssubsets.mpr (Finset.erase_ssubset hv))
    unfold Dominating at hT
    push Not at hT
    obtain ⟨u, hu1, hu2⟩ := hT
    have key : ∀ w, nb u w → w ∈ S → w = v := by
      intro w hn hw
      by_contra hne
      rcases hn with h | h
      · subst h; exact hu1 (Finset.mem_erase.mpr ⟨hne, hw⟩)
      · exact hu2 w (Finset.mem_erase.mpr ⟨hne, hw⟩) h
    refine ⟨u, ?_, key⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hnot : u ∉ S := fun h => hu1 (Finset.mem_erase.mpr ⟨huv, h⟩)
      rcases hD u with h | ⟨w, hw, ha⟩
      · exact absurd h hnot
      · have e := key w (Or.inr ha) hw
        subst e; exact adj_symm ha
  · rintro ⟨hD, hP⟩
    refine ⟨hD, fun T hT hTD => ?_⟩
    rw [Finset.mem_ssubsets] at hT
    obtain ⟨v, hvS, hvT⟩ := Finset.exists_of_ssubset hT
    obtain ⟨u, _, hu⟩ := hP v hvS
    rcases hTD u with h | ⟨w, hw, ha⟩
    · have e := hu u (Or.inl rfl) (hT.1 h); subst e; exact hvT h
    · have e := hu w (Or.inr ha) (hT.1 hw); subst e; exact hvT hw

/-- a private neighbour of a cycle vertex `i ∈ S` is one of four vertices -/
lemma priv_l {n : ℕ} (S : Finset (V n)) (i : Fin (2 * n))
    (h : ∃ u, nb (Sum.inl i) u ∧ ∀ w, nb u w → w ∈ S → w = Sum.inl i) :
    (∀ w, nb (Sum.inl i) w → w ∈ S → w = Sum.inl i) ∨
    (∀ w, nb (Sum.inl (sc i)) w → w ∈ S → w = Sum.inl i) ∨
    (∀ w, nb (Sum.inl (pd i)) w → w ∈ S → w = Sum.inl i) ∨
    (∀ w, nb (Sum.inr (apx i)) w → w ∈ S → w = Sum.inl i) := by
  obtain ⟨u, hu, hP⟩ := h
  rcases hu with rfl | hu
  · exact Or.inl hP
  · rcases nbrs_l i u hu with rfl | rfl | rfl
    · exact Or.inr (Or.inl hP)
    · exact Or.inr (Or.inr (Or.inl hP))
    · exact Or.inr (Or.inr (Or.inr hP))

/-! ### Connectivity -/

lemma conn_nb {n : ℕ} {S : Finset (V n)} (hC : Connected S) {v w : V n} (hv : v ∈ S) (hw : w ∈ S)
    (hne : v ≠ w) : ∃ u ∈ S, Adj v u := by
  obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hC.2 {v} (by simpa using hv) (by simp)
    (fun h => hne (by rw [← h] at hw; exact (Finset.mem_singleton.mp hw).symm))
  rw [Finset.mem_singleton] at hx
  subst hx
  exact ⟨y, hy, hxy⟩


/-! ### Apices -/

lemma nb_adj {n : ℕ} {u w : V n} (h : Adj w u) : nb u w := Or.inr h

theorem not_both {n : ℕ} (S : Finset (V n)) (hM : MinimalDominating S) (hC : Connected S) :
    ¬ (Sum.inr 0 ∈ S ∧ Sum.inr 1 ∈ S) := by
  rintro ⟨h0, h1⟩
  have hall : ∀ b : Fin 2, (Sum.inr b : V n) ∈ S := by
    intro b; fin_cases b
    · exact h0
    · exact h1
  have hcyc : ∀ i, (Sum.inl i : V n) ∉ S := by
    intro i hi
    obtain ⟨_, hP⟩ := (minimal_iff S).mp hM
    rcases priv_l S i (hP _ hi) with h | h | h | h
    · exact absurd (h _ (nb_adj (adj_symm (adj_apx i))) (hall _)) (by simp)
    · exact absurd (h _ (nb_adj (adj_symm (adj_apx _))) (hall _)) (by simp)
    · exact absurd (h _ (nb_adj (adj_symm (adj_apx _))) (hall _)) (by simp)
    · exact absurd (h _ (Or.inl rfl) (hall _)) (by simp)
  obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hC.2 {Sum.inr 0} (by simpa using h0) (by simp)
    (fun h => by
      have := h ▸ h1
      simp at this)
  rw [Finset.mem_singleton] at hx
  subst hx
  rcases y with j | c
  · exact hcyc j hy
  · exact adj_rr _ _ hxy

lemma sc3_far {n : ℕ} (hn : 3 ≤ n) (i u : Fin (2 * n)) (hu : u = pd i ∨ u = i ∨ u = sc i) :
    u ≠ sc (sc (sc i)) ∧ ¬ Adj (Sum.inl u : V n) (Sum.inl (sc (sc (sc i)))) := by
  rw [adj_ll]
  have hi := i.isLt
  have e1 := sc_val i
  have e2 := sc_val (sc i)
  have e3 := sc_val (sc (sc i))
  have e4 := sc_val u
  have e5 := pd_val u
  have e6 := pd_val i
  have hu' : u.val = (pd i).val ∨ u.val = i.val ∨ u.val = (sc i).val := by
    rcases hu with rfl | rfl | rfl <;> simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Fin.val h
    split_ifs at e1 e2 e3 e6 <;> omega
  · rcases h with h | h <;> have h' := congrArg Fin.val h <;> split_ifs at e1 e2 e3 e4 e5 e6 <;> omega

theorem some_apex {n : ℕ} (hn : 3 ≤ n) (S : Finset (V n)) (hM : MinimalDominating S)
    (hC : Connected S) : Sum.inr 0 ∈ S ∨ Sum.inr 1 ∈ S := by
  by_contra hno
  push Not at hno
  have hap : ∀ b : Fin 2, (Sum.inr b : V n) ∉ S := by
    intro b; fin_cases b
    · exact hno.1
    · exact hno.2
  obtain ⟨hD, hP⟩ := (minimal_iff S).mp hM
  -- members are cycle vertices
  have hmem : ∀ v ∈ S, ∃ i, v = (Sum.inl i : V n) := by
    intro v hv
    rcases v with i | b
    · exact ⟨i, rfl⟩
    · exact absurd hv (hap b)
  -- a member of each parity
  have hpar : ∀ b : Fin 2, ∃ i, apx i = b ∧ (Sum.inl i : V n) ∈ S := by
    intro b
    rcases hD (Sum.inr b) with h | ⟨u, hu, ha⟩
    · exact absurd h (hap b)
    · obtain ⟨i, rfl⟩ := hmem u hu
      exact ⟨i, (adj_lr' i b).mp ha, hu⟩
  -- every member has a cycle neighbour in S
  have hnbr : ∀ i, (Sum.inl i : V n) ∈ S → (Sum.inl (sc i) : V n) ∈ S ∨ (Sum.inl (pd i) : V n) ∈ S := by
    intro i hi
    obtain ⟨j, hj, hjS⟩ := hpar (oth (apx i))
    have hne : (Sum.inl i : V n) ≠ Sum.inl j := by
      intro h; rw [Sum.inl.injEq] at h; subst h; exact oth_ne _ hj.symm
    obtain ⟨u, hu, ha⟩ := conn_nb hC hi hjS hne
    rcases nbrs_l i u (adj_symm ha) with rfl | rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
    · exact absurd hu (hap _)
  -- the three-vertex window
  have hwin : ∃ i, ∀ v ∈ S, v = Sum.inl (pd i) ∨ v = Sum.inl i ∨ v = Sum.inl (sc i) := by
    by_cases hα : ∃ i, (Sum.inl i : V n) ∈ S ∧
        ∀ w, nb (Sum.inr (apx i)) w → w ∈ S → w = Sum.inl i
    · obtain ⟨i, hi, hPi⟩ := hα
      refine ⟨i, fun v hv => ?_⟩
      obtain ⟨j, rfl⟩ := hmem v hv
      by_cases hji : j = i
      · subst hji; exact Or.inr (Or.inl rfl)
      have hpj : apx j ≠ apx i := by
        intro h
        have := hPi (Sum.inl j) (nb_adj ((adj_lr' j _).mpr h)) hv
        exact hji (Sum.inl.inj this)
      rcases hnbr j hv with h | h
      · have hk : apx (sc j) = apx i := by
          rw [apx_sc]; rcases fin2_cases (apx i) (apx j) with h' | h'
          · exact absurd h' hpj
          · rw [h']; apply Fin.ext; simp [oth]; omega
        have := hPi _ (nb_adj ((adj_lr' _ _).mpr hk)) h
        have := Sum.inl.inj this
        left; rw [← this, pd_sc]
      · have hk : apx (pd j) = apx i := by
          rw [apx_pd]; rcases fin2_cases (apx i) (apx j) with h' | h'
          · exact absurd h' hpj
          · rw [h']; apply Fin.ext; simp [oth]; omega
        have := hPi _ (nb_adj ((adj_lr' _ _).mpr hk)) h
        have := Sum.inl.inj this
        right; right; rw [← this, sc_pd]
    · push Not at hα
      -- every member has a cycle private neighbour
      have hcp : ∀ i, (Sum.inl i : V n) ∈ S →
          ((Sum.inl (sc i) : V n) ∉ S ∧ (Sum.inl (sc (sc i)) : V n) ∉ S) ∨
          ((Sum.inl (pd i) : V n) ∉ S ∧ (Sum.inl (pd (pd i)) : V n) ∉ S) := by
        intro i hi
        rcases priv_l S i (hP _ hi) with h | h | h | h
        · exfalso
          rcases hnbr i hi with h' | h'
          · exact sc_ne i (Sum.inl.inj (h _ (nb_adj (adj_symm (adj_sc i))) h'))
          · exact pd_ne i (Sum.inl.inj (h _ (nb_adj (adj_symm (adj_pd i))) h'))
        · left
          refine ⟨fun h' => sc_ne i (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
          have := Sum.inl.inj (h _ (nb_adj (adj_symm (adj_sc _))) h')
          have h2 := congrArg pd this
          rw [pd_sc] at h2
          exact sc_ne_pd hn i h2
        · right
          refine ⟨fun h' => pd_ne i (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
          have := Sum.inl.inj (h _ (nb_adj (adj_symm (adj_pd _))) h')
          have h2 := congrArg sc this
          rw [sc_pd] at h2
          exact sc_ne_pd hn i h2.symm
        · obtain ⟨w, hw1, hw2, hw3⟩ := hα i hi
          exact absurd (h w hw1 hw2) hw3
      obtain ⟨i, -, hiS⟩ := hpar 0
      refine ⟨i, ?_⟩
      have nb_in : ∀ (x : Fin (2 * n)) (y : V n), y ∈ S → Adj (Sum.inl x) y →
          y = Sum.inl (sc x) ∨ y = Sum.inl (pd x) := by
        intro x y hy ha
        rcases nbrs_l x y (adj_symm ha) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · subst h; exact absurd hy (hap _)
      have closed : ∀ k : Fin (2 * n), (Sum.inl k : V n) ∈ S →
          (∀ y ∈ S, (Adj (Sum.inl i) y ∨ Adj (Sum.inl k) y) → y = Sum.inl i ∨ y = Sum.inl k) →
          ∀ v ∈ S, v = Sum.inl i ∨ v = Sum.inl k := by
        intro k hk hcl
        by_contra hcon
        push Not at hcon
        obtain ⟨v, hv, hv1, hv2⟩ := hcon
        obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hC.2 {Sum.inl i, Sum.inl k}
          (Finset.mem_powerset.mpr <| by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hiS
            · exact hk)
          (by simp)
          (fun h => by
            have := h ▸ hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h'
            · exact hv1 h'
            · exact hv2 h')
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hyA
        push Not at hyA
        rcases hx with rfl | rfl
        · rcases hcl y hy (Or.inl hxy) with h | h
          · exact hyA.1 h
          · exact hyA.2 h
        · rcases hcl y hy (Or.inr hxy) with h | h
          · exact hyA.1 h
          · exact hyA.2 h
      rcases hcp i hiS with ⟨hs1, hs2⟩ | ⟨hp1, hp2⟩
      · have hpi : (Sum.inl (pd i) : V n) ∈ S := by
          rcases hnbr i hiS with h | h
          · exact absurd h hs1
          · exact h
        have hk2 : (Sum.inl (pd (pd i)) : V n) ∉ S := by
          rcases hcp (pd i) hpi with ⟨h1, _⟩ | ⟨h2, _⟩
          · rw [sc_pd] at h1; exact absurd hiS h1
          · exact h2
        have := closed (pd i) hpi (by
          intro y hy ha
          rcases ha with ha | ha
          · rcases nb_in i y hy ha with rfl | rfl
            · exact absurd hy hs1
            · exact Or.inr rfl
          · rcases nb_in (pd i) y hy ha with rfl | rfl
            · rw [sc_pd]; exact Or.inl rfl
            · exact absurd hy hk2)
        intro v hv
        rcases this v hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · have hsi : (Sum.inl (sc i) : V n) ∈ S := by
          rcases hnbr i hiS with h | h
          · exact h
          · exact absurd h hp1
        have hk2 : (Sum.inl (sc (sc i)) : V n) ∉ S := by
          rcases hcp (sc i) hsi with ⟨h2, _⟩ | ⟨h1, _⟩
          · exact h2
          · rw [pd_sc] at h1; exact absurd hiS h1
        have := closed (sc i) hsi (by
          intro y hy ha
          rcases ha with ha | ha
          · rcases nb_in i y hy ha with rfl | rfl
            · exact Or.inr rfl
            · exact absurd hy hp1
          · rcases nb_in (sc i) y hy ha with rfl | rfl
            · exact absurd hy hk2
            · rw [pd_sc]; exact Or.inl rfl)
        intro v hv
        rcases this v hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  obtain ⟨i, hi⟩ := hwin
  have hx := hD (Sum.inl (sc (sc (sc i))))
  rcases hx with hx | ⟨u, hu, ha⟩
  · rcases hi _ hx with h | h | h <;> have h' := Sum.inl.inj h
    · exact (sc3_far hn i (pd i) (Or.inl rfl)).1 h'.symm
    · exact (sc3_far hn i i (Or.inr (Or.inl rfl))).1 h'.symm
    · exact (sc3_far hn i (sc i) (Or.inr (Or.inr rfl))).1 h'.symm
  · rcases hi u hu with rfl | rfl | rfl
    · exact (sc3_far hn i (pd i) (Or.inl rfl)).2 ha
    · exact (sc3_far hn i i (Or.inr (Or.inl rfl))).2 ha
    · exact (sc3_far hn i (sc i) (Or.inr (Or.inr rfl))).2 ha


/-! ### One apex: characterisation -/

lemma oth_oth (b : Fin 2) : oth (oth b) = b := by
  apply Fin.ext; simp only [oth]; omega

lemma apx_cases {n : ℕ} (i : Fin (2 * n)) (b : Fin 2) : apx i = b ∨ apx i = oth b := fin2_cases b (apx i)

def Cnd {n : ℕ} (S : Finset (V n)) (b : Fin 2) : Prop :=
  (∃ o, apx o = oth b ∧ (Sum.inl o : V n) ∈ S ∧ ∀ i, apx i = oth b → (Sum.inl i : V n) ∈ S → i = o) ∧
  (∀ i, apx i = oth b → (Sum.inl (pd i) : V n) ∈ S ∨ (Sum.inl (sc i) : V n) ∈ S) ∧
  (∀ i, apx i = b → (Sum.inl i : V n) ∈ S →
    ((Sum.inl (pd i) : V n) ∉ S ∧ (Sum.inl (pd (pd i)) : V n) ∉ S) ∨
    ((Sum.inl (sc i) : V n) ∉ S ∧ (Sum.inl (sc (sc i)) : V n) ∉ S)) ∧
  (∃ w, apx w = b ∧ (Sum.inl w : V n) ∉ S ∧ (Sum.inl (pd w) : V n) ∉ S ∧ (Sum.inl (sc w) : V n) ∉ S)

lemma sc_sc_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin (2 * n)) : sc (sc i) ≠ i := by
  intro h
  have h2 := congrArg pd h
  rw [pd_sc] at h2
  exact sc_ne_pd hn i h2

lemma pd_pd_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin (2 * n)) : pd (pd i) ≠ i := by
  intro h
  have h2 := congrArg sc h
  rw [sc_pd] at h2
  exact sc_ne_pd hn i h2.symm

theorem char_fwd {n : ℕ} (hn : 3 ≤ n) (S : Finset (V n)) (b : Fin 2) (hb : (Sum.inr b : V n) ∈ S)
    (hM : MinimalDominating S) (hC : Connected S) : (Sum.inr (oth b) : V n) ∉ S ∧ Cnd S b := by
  have hnb : (Sum.inr (oth b) : V n) ∉ S := by
    intro h
    apply not_both S hM hC
    rcases fin2_cases 0 b with rfl | rfl
    · exact ⟨hb, h⟩
    · rw [oth_oth] at h
      exact ⟨h, hb⟩
  refine ⟨hnb, ?_⟩
  obtain ⟨hD, hP⟩ := (minimal_iff S).mp hM
  -- the S-neighbours of an opposite member lie on the cycle
  have onb : ∀ o, apx o = oth b → (Sum.inl o : V n) ∈ S →
      (Sum.inl (pd o) : V n) ∈ S ∨ (Sum.inl (sc o) : V n) ∈ S := by
    intro o ho hoS
    obtain ⟨u, hu, ha⟩ := conn_nb hC hoS hb (by simp)
    rcases nbrs_l o u (adj_symm ha) with rfl | rfl | rfl
    · exact Or.inr hu
    · exact Or.inl hu
    · rw [ho] at hu; exact absurd hu hnb
  have apsc : ∀ o : Fin (2 * n), apx o = oth b → apx (sc o) = b := by
    intro o ho; rw [apx_sc, ho, oth_oth]
  have appd : ∀ o : Fin (2 * n), apx o = oth b → apx (pd o) = b := by
    intro o ho; rw [apx_pd, ho, oth_oth]
  obtain ⟨o, ho, hoS⟩ : ∃ o, apx o = oth b ∧ (Sum.inl o : V n) ∈ S := by
    rcases hD (Sum.inr (oth b)) with h | ⟨u, hu, ha⟩
    · exact absurd h hnb
    · rcases u with i | c
      · exact ⟨i, (adj_lr' i _).mp ha, hu⟩
      · exact absurd ha (adj_rr _ _)
  refine ⟨⟨o, ho, hoS, ?_⟩, ?_, ?_, ?_⟩
  · -- uniqueness of the opposite member
    rcases priv_l S o (hP _ hoS) with h | h | h | h
    · exfalso
      rcases onb o ho hoS with h' | h'
      · exact pd_ne o (Sum.inl.inj (h _ (nb_adj (adj_symm (adj_pd o))) h'))
      · exact sc_ne o (Sum.inl.inj (h _ (nb_adj (adj_symm (adj_sc o))) h'))
    · exfalso
      have := h (Sum.inr b) (nb_adj ((adj_rl _ _).mpr (by rw [← apsc o ho]; rfl))) hb
      simp at this
    · exfalso
      have := h (Sum.inr b) (nb_adj ((adj_rl _ _).mpr (by rw [← appd o ho]; rfl))) hb
      simp at this
    · intro i hi hiS
      rw [ho] at h
      exact Sum.inl.inj (h _ (nb_adj ((adj_lr' i _).mpr hi)) hiS)
  · intro i hi
    by_cases hiS : (Sum.inl i : V n) ∈ S
    · exact onb i hi hiS
    · rcases hD (Sum.inl i) with h | ⟨u, hu, ha⟩
      · exact absurd h hiS
      · rcases nbrs_l i u ha with rfl | rfl | rfl
        · exact Or.inr hu
        · exact Or.inl hu
        · rw [hi] at hu; exact absurd hu hnb
  · intro e he heS
    rcases priv_l S e (hP _ heS) with h | h | h | h
    · exfalso
      have := h (Sum.inr b) (nb_adj ((adj_rl _ _).mpr (by rw [← he]; rfl))) hb
      simp at this
    · right
      refine ⟨fun h' => sc_ne e (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
      exact sc_sc_ne hn e (Sum.inl.inj (h _ (nb_adj (adj_symm (adj_sc _))) h'))
    · left
      refine ⟨fun h' => pd_ne e (Sum.inl.inj (h _ (Or.inl rfl) h')), fun h' => ?_⟩
      exact pd_pd_ne hn e (Sum.inl.inj (h _ (nb_adj (adj_symm (adj_pd _))) h'))
    · exfalso
      rw [he] at h
      have := h (Sum.inr b) (Or.inl rfl) hb
      simp at this
  · obtain ⟨u, hu, hPu⟩ := hP _ hb
    rcases hu with rfl | hu
    · exfalso
      rcases onb o ho hoS with h' | h'
      · have := hPu _ (nb_adj ((adj_lr' _ _).mpr (appd o ho))) h'; simp at this
      · have := hPu _ (nb_adj ((adj_lr' _ _).mpr (apsc o ho))) h'; simp at this
    · rcases u with w | c
      · have hw : apx w = b := (adj_lr' w b).mp hu
        refine ⟨w, hw, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
        · have := hPu _ (Or.inl rfl) h'; simp at this
        · have := hPu _ (nb_adj (adj_symm (adj_pd w))) h'; simp at this
        · have := hPu _ (nb_adj (adj_symm (adj_sc w))) h'; simp at this
      · exact absurd hu (adj_rr _ _)

theorem char_bwd {n : ℕ} (S : Finset (V n)) (b : Fin 2) (hb : (Sum.inr b : V n) ∈ S)
    (hnb : (Sum.inr (oth b) : V n) ∉ S) (h : Cnd S b) : Connected S ∧ MinimalDominating S := by
  obtain ⟨⟨o, ho, hoS, huniq⟩, hCb, hCc, ⟨w, hw, hw1, hw2, hw3⟩⟩ := h
  have apsc : ∀ o : Fin (2 * n), apx o = oth b → apx (sc o) = b := by
    intro o ho; rw [apx_sc, ho, oth_oth]
  have appd : ∀ o : Fin (2 * n), apx o = oth b → apx (pd o) = b := by
    intro o ho; rw [apx_pd, ho, oth_oth]
  -- members are the apex b and cycle vertices
  have hapS : ∀ c : Fin 2, (Sum.inr c : V n) ∈ S → c = b := by
    intro c hc
    rcases fin2_cases b c with h | h
    · exact h
    · subst h; exact absurd hc hnb
  -- an even neighbour of the opposite member
  obtain ⟨e, he, heS, hoe⟩ : ∃ e, apx e = b ∧ (Sum.inl e : V n) ∈ S ∧ Adj (Sum.inl e : V n) (Sum.inl o) := by
    rcases hCb o ho with h | h
    · exact ⟨pd o, appd o ho, h, adj_symm (adj_pd o)⟩
    · exact ⟨sc o, apsc o ho, h, adj_symm (adj_sc o)⟩
  refine ⟨⟨⟨_, hb⟩, fun A hA hAne hAS => ?_⟩, (minimal_iff S).mpr ⟨fun v => ?_, fun v hv => ?_⟩⟩
  · rw [Finset.mem_powerset] at hA
    by_cases hbA : (Sum.inr b : V n) ∈ A
    · obtain ⟨v, hvS, hvA⟩ : ∃ v ∈ S, v ∉ A := by
        by_contra hcon
        push Not at hcon
        exact hAS (Finset.Subset.antisymm hA hcon)
      rcases v with i | c
      · rcases apx_cases i b with hi | hi
        · exact ⟨_, hbA, _, hvS, hvA, (adj_rl i b).mpr (by rw [← hi]; rfl)⟩
        · have hio := huniq i hi hvS
          subst hio
          by_cases heA : (Sum.inl e : V n) ∈ A
          · exact ⟨_, heA, _, hvS, hvA, hoe⟩
          · exact ⟨_, hbA, _, heS, heA, (adj_rl e b).mpr (by rw [← he]; rfl)⟩
      · have := hapS c hvS; subst this; exact absurd hbA hvA
    · obtain ⟨u, huA⟩ := hAne
      have huS := hA huA
      rcases u with i | c
      · rcases apx_cases i b with hi | hi
        · exact ⟨_, huA, _, hb, hbA, (adj_lr' i b).mpr hi⟩
        · have hio := huniq i hi huS
          subst hio
          by_cases heA : (Sum.inl e : V n) ∈ A
          · exact ⟨_, heA, _, hb, hbA, (adj_lr' e b).mpr he⟩
          · exact ⟨_, huA, _, heS, heA, adj_symm hoe⟩
      · have := hapS c huS; subst this; exact absurd huA hbA
  · -- domination
    rcases v with i | c
    · rcases apx_cases i b with hi | hi
      · exact Or.inr ⟨_, hb, (adj_rl i b).mpr (by rw [← hi]; rfl)⟩
      · by_cases hiS : (Sum.inl i : V n) ∈ S
        · exact Or.inl hiS
        · rcases hCb i hi with h | h
          · exact Or.inr ⟨_, h, adj_symm (adj_pd i)⟩
          · exact Or.inr ⟨_, h, adj_symm (adj_sc i)⟩
    · rcases fin2_cases b c with h | h
      · subst h; exact Or.inl hb
      · subst h; exact Or.inr ⟨_, hoS, (adj_lr' o _).mpr ho⟩
  · -- private neighbours
    rcases v with i | c
    · rcases apx_cases i b with hi | hi
      · rcases hCc i hi hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨Sum.inl (pd i), nb_adj (adj_symm (adj_pd i)), fun x hx hxS => ?_⟩
          rcases hx with rfl | hx
          · exact absurd hxS h1
          · rcases nbrs_l (pd i) x hx with rfl | rfl | rfl
            · rw [sc_pd]
            · exact absurd hxS h2
            · rw [apx_pd, hi] at hxS
              exact absurd hxS hnb
        · refine ⟨Sum.inl (sc i), nb_adj (adj_symm (adj_sc i)), fun x hx hxS => ?_⟩
          rcases hx with rfl | hx
          · exact absurd hxS h1
          · rcases nbrs_l (sc i) x hx with rfl | rfl | rfl
            · exact absurd hxS h2
            · rw [pd_sc]
            · rw [apx_sc, hi] at hxS
              exact absurd hxS hnb
      · have hio := huniq i hi hv
        subst hio
        refine ⟨Sum.inr (oth b), nb_adj ((adj_lr' _ _).mpr hi), fun x hx hxS => ?_⟩
        rcases hx with rfl | hx
        · exact absurd hxS hnb
        · rcases x with j | c
          · rw [huniq j ((adj_lr' j _).mp hx) hxS]
          · exact absurd hx (adj_rr _ _)
    · have := hapS c hv
      subst this
      refine ⟨Sum.inl w, nb_adj ((adj_lr' w c).mpr hw), fun x hx hxS => ?_⟩
      rcases hx with rfl | hx
      · exact absurd hxS hw1
      · rcases nbrs_l w x hx with rfl | rfl | rfl
        · exact absurd hxS hw3
        · exact absurd hxS hw2
        · rw [hw]


/-! ### Columns -/

def cv {n : ℕ} (b : Fin 2) (k : Fin n) : Fin (2 * n) := ⟨2 * k.val + b.val, by omega⟩

def ov {n : ℕ} (b : Fin 2) (k : Fin n) : Fin (2 * n) := sc (cv b k)

def nx {n : ℕ} (k : Fin n) : Fin n := ⟨(k.val + 1) % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩

def pv {n : ℕ} (k : Fin n) : Fin n := ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩

lemma nx_val {n : ℕ} (k : Fin n) : (nx k).val = if k.val + 1 = n then 0 else k.val + 1 := mod_succ k.isLt

lemma pv_val {n : ℕ} (k : Fin n) : (pv k).val = if k.val = 0 then n - 1 else k.val - 1 := by
  unfold pv
  simp only
  split_ifs with h
  · rw [h, Nat.mod_eq_of_lt (by have := k.isLt; omega)]; omega
  · rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]

lemma pv_nx {n : ℕ} (k : Fin n) : pv (nx k) = k := by
  apply Fin.ext; rw [pv_val, nx_val]; have := k.isLt
  by_cases h : k.val + 1 = n
  · rw [if_pos h, if_pos rfl]; omega
  · rw [if_neg h, if_neg (by omega)]; omega

lemma nx_pv {n : ℕ} (k : Fin n) : nx (pv k) = k := by
  apply Fin.ext; rw [nx_val, pv_val]; have := k.isLt
  by_cases h : k.val = 0
  · rw [if_pos h, if_pos (by omega)]; omega
  · rw [if_neg h, if_neg (by omega)]; omega

lemma apx_cv {n : ℕ} (b : Fin 2) (k : Fin n) : apx (cv b k) = b := by
  apply Fin.ext; simp only [apx, cv]; omega

lemma apx_ov {n : ℕ} (b : Fin 2) (k : Fin n) : apx (ov b k) = oth b := by
  unfold ov; rw [apx_sc, apx_cv]

lemma cv_surj {n : ℕ} (b : Fin 2) (i : Fin (2 * n)) (h : apx i = b) : ∃ k : Fin n, cv b k = i := by
  have h' := congrArg Fin.val h
  simp only [apx] at h'
  exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by simp only [cv]; omega)⟩

lemma ov_surj {n : ℕ} (b : Fin 2) (i : Fin (2 * n)) (h : apx i = oth b) : ∃ k : Fin n, ov b k = i := by
  obtain ⟨k, hk⟩ := cv_surj b (pd i) (by rw [apx_pd, h, oth_oth])
  exact ⟨k, by unfold ov; rw [hk, sc_pd]⟩

lemma cv_inj {n : ℕ} (b : Fin 2) {k k' : Fin n} (h : cv b k = cv b k') : k = k' := by
  have := congrArg Fin.val h; simp only [cv] at this; exact Fin.ext (by omega)

lemma ov_inj {n : ℕ} (b : Fin 2) {k k' : Fin n} (h : ov b k = ov b k') : k = k' := by
  have := congrArg pd h; unfold ov at this; rw [pd_sc, pd_sc] at this; exact cv_inj b this

lemma cv_ne_ov {n : ℕ} (b : Fin 2) (k k' : Fin n) : cv b k ≠ ov b k' := by
  intro h; have := congrArg apx h; rw [apx_cv, apx_ov] at this; exact oth_ne b this.symm

lemma pd_cv {n : ℕ} (b : Fin 2) (k : Fin n) : pd (cv b k) = ov b (pv k) := by
  apply Fin.ext
  unfold ov
  rw [pd_val, sc_val]
  have h3 := pv_val k
  have hv1 : (cv b k).val = 2 * k.val + b.val := rfl
  have hv2 : (cv b (pv k)).val = 2 * (pv k).val + b.val := rfl
  rw [hv1, hv2]
  generalize (pv k).val = m at h3 ⊢
  have := k.isLt; have := b.isLt
  split_ifs at h3 ⊢ <;> omega

lemma sc_ov {n : ℕ} (b : Fin 2) (k : Fin n) : sc (ov b k) = cv b (nx k) := by
  have h := pd_cv b (nx k)
  rw [pv_nx] at h
  rw [← h, sc_pd]

lemma pd_ov {n : ℕ} (b : Fin 2) (k : Fin n) : pd (ov b k) = cv b k := pd_sc _

/-! ### Sets from columns -/

def cond {n : ℕ} (j : Fin n) (e : Fin n → Bool) : Prop :=
  (∀ k, e k = true ∨ e (nx k) = true) ∧
  (∀ k, e k = true → (pv k ≠ j ∧ e (pv k) = false) ∨ (k ≠ j ∧ e (nx k) = false)) ∧
  (∃ k, e k = false ∧ pv k ≠ j ∧ k ≠ j)

instance {n : ℕ} (j : Fin n) (e : Fin n → Bool) : Decidable (cond j e) := by unfold cond; infer_instance

def mk {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) : Finset (V n) :=
  univ.filter (fun v => v = Sum.inr b ∨ (∃ k, v = Sum.inl (cv b k) ∧ e k = true) ∨ v = Sum.inl (ov b j))

lemma mem_mk_r {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) (c : Fin 2) :
    (Sum.inr c : V n) ∈ mk b j e ↔ c = b := by
  simp [mk]

lemma mem_mk_cv {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) (k : Fin n) :
    (Sum.inl (cv b k) : V n) ∈ mk b j e ↔ e k = true := by
  simp only [mk, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, Sum.inl.injEq, false_or]
  constructor
  · rintro (⟨k', hk', he⟩ | h)
    · rw [cv_inj b hk']; exact he
    · exact absurd h (cv_ne_ov b k j)
  · intro h; exact Or.inl ⟨k, rfl, h⟩

lemma mem_mk_ov {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) (k : Fin n) :
    (Sum.inl (ov b k) : V n) ∈ mk b j e ↔ k = j := by
  simp only [mk, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, Sum.inl.injEq, false_or]
  constructor
  · rintro (⟨k', hk', _⟩ | h)
    · exact absurd hk'.symm (cv_ne_ov b k' k)
    · exact ov_inj b h
  · intro h; subst h; exact Or.inr rfl

lemma bool_ne_true (x : Bool) : ¬ (x = true) ↔ x = false := by cases x <;> simp

theorem mk_cnd {n : ℕ} (b : Fin 2) (j : Fin n) (e : Fin n → Bool) : Cnd (mk b j e) b ↔ cond j e := by
  unfold Cnd cond
  have hCa : ∃ o, apx o = oth b ∧ (Sum.inl o : V n) ∈ mk b j e ∧
      ∀ i, apx i = oth b → (Sum.inl i : V n) ∈ mk b j e → i = o := by
    refine ⟨ov b j, apx_ov b j, (mem_mk_ov b j e j).mpr rfl, fun i hi hiS => ?_⟩
    obtain ⟨k, rfl⟩ := ov_surj b i hi
    rw [mem_mk_ov] at hiS
    rw [hiS]
  have e1 : (∀ i, apx i = oth b → (Sum.inl (pd i) : V n) ∈ mk b j e ∨ (Sum.inl (sc i) : V n) ∈ mk b j e) ↔
      ∀ k, e k = true ∨ e (nx k) = true := by
    constructor
    · intro h k
      have := h (ov b k) (apx_ov b k)
      rwa [pd_ov, sc_ov, mem_mk_cv, mem_mk_cv] at this
    · intro h i hi
      obtain ⟨k, rfl⟩ := ov_surj b i hi
      rw [pd_ov, sc_ov, mem_mk_cv, mem_mk_cv]
      exact h k
  have e2 : (∀ i, apx i = b → (Sum.inl i : V n) ∈ mk b j e →
      ((Sum.inl (pd i) : V n) ∉ mk b j e ∧ (Sum.inl (pd (pd i)) : V n) ∉ mk b j e) ∨
      ((Sum.inl (sc i) : V n) ∉ mk b j e ∧ (Sum.inl (sc (sc i)) : V n) ∉ mk b j e)) ↔
      ∀ k, e k = true → (pv k ≠ j ∧ e (pv k) = false) ∨ (k ≠ j ∧ e (nx k) = false) := by
    have key : ∀ k : Fin n,
        ((Sum.inl (pd (cv b k)) : V n) ∉ mk b j e ∧ (Sum.inl (pd (pd (cv b k))) : V n) ∉ mk b j e) ∨
        ((Sum.inl (sc (cv b k)) : V n) ∉ mk b j e ∧ (Sum.inl (sc (sc (cv b k))) : V n) ∉ mk b j e) ↔
        (pv k ≠ j ∧ e (pv k) = false) ∨ (k ≠ j ∧ e (nx k) = false) := by
      intro k
      rw [pd_cv, pd_ov, show sc (cv b k) = ov b k from rfl, sc_ov, mem_mk_ov, mem_mk_cv, mem_mk_ov,
        mem_mk_cv, bool_ne_true, bool_ne_true]
    constructor
    · intro h k hk
      exact (key k).mp (h (cv b k) (apx_cv b k) ((mem_mk_cv b j e k).mpr hk))
    · intro h i hi hiS
      obtain ⟨k, rfl⟩ := cv_surj b i hi
      rw [mem_mk_cv] at hiS
      exact (key k).mpr (h k hiS)
  have e3 : (∃ w, apx w = b ∧ (Sum.inl w : V n) ∉ mk b j e ∧ (Sum.inl (pd w) : V n) ∉ mk b j e ∧
      (Sum.inl (sc w) : V n) ∉ mk b j e) ↔ ∃ k, e k = false ∧ pv k ≠ j ∧ k ≠ j := by
    constructor
    · rintro ⟨w, hw, h1, h2, h3⟩
      obtain ⟨k, rfl⟩ := cv_surj b w hw
      rw [mem_mk_cv, bool_ne_true] at h1
      rw [pd_cv, mem_mk_ov] at h2
      rw [show sc (cv b k) = ov b k from rfl, mem_mk_ov] at h3
      exact ⟨k, h1, h2, h3⟩
    · rintro ⟨k, h1, h2, h3⟩
      refine ⟨cv b k, apx_cv b k, ?_, ?_, ?_⟩
      · rw [mem_mk_cv, bool_ne_true]; exact h1
      · rw [pd_cv, mem_mk_ov]; exact h2
      · rw [show sc (cv b k) = ov b k from rfl, mem_mk_ov]; exact h3
  rw [e1, e2, e3]
  exact ⟨fun h => h.2, fun h => ⟨hCa, h⟩⟩


/-! ### Counting -/

theorem card_b {n : ℕ} (hn : 3 ≤ n) (b : Fin 2) :
    ((univ : Finset (Finset (V n))).filter
      (fun S => (Connected S ∧ MinimalDominating S) ∧ (Sum.inr b : V n) ∈ S)).card =
    ((univ : Finset (Fin n × (Fin n → Bool))).filter (fun p => cond p.1 p.2)).card := by
  symm
  refine Finset.card_bij (fun p _ => mk b p.1 p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hb : (Sum.inr b : V n) ∈ mk b p.1 p.2 := (mem_mk_r _ _ _ _).mpr rfl
    have hnb : (Sum.inr (oth b) : V n) ∉ mk b p.1 p.2 := by
      rw [mem_mk_r]; exact oth_ne b
    exact ⟨char_bwd _ b hb hnb ((mk_cnd b p.1 p.2).mpr hp), hb⟩
  · intro p _ q _ h
    have hj : p.1 = q.1 := by
      have : (Sum.inl (ov b p.1) : V n) ∈ mk b q.1 q.2 := h ▸ (mem_mk_ov b p.1 p.2 p.1).mpr rfl
      exact (mem_mk_ov b q.1 q.2 p.1).mp this
    have he : p.2 = q.2 := by
      funext k
      have := congrArg (fun S => (Sum.inl (cv b k) : V n) ∈ S) h
      simp only [mem_mk_cv] at this
      exact Bool.eq_iff_iff.mpr (Iff.of_eq this)
    exact Prod.ext hj he
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨⟨hC, hM⟩, hb⟩ := hS
    obtain ⟨hnb, hcnd⟩ := char_fwd hn S b hb hM hC
    obtain ⟨o, ho, hoS, huniq⟩ := hcnd.1
    obtain ⟨j, rfl⟩ := ov_surj b o ho
    have hS : mk b j (fun k => decide ((Sum.inl (cv b k) : V n) ∈ S)) = S := by
      ext v
      rcases v with i | c
      · rcases apx_cases i b with hi | hi
        · obtain ⟨k, rfl⟩ := cv_surj b i hi
          rw [mem_mk_cv, decide_eq_true_iff]
        · obtain ⟨k, rfl⟩ := ov_surj b i hi
          rw [mem_mk_ov]
          constructor
          · intro h; subst h; exact hoS
          · intro h; exact ov_inj b (huniq _ (apx_ov b k) h)
      · rw [mem_mk_r]
        constructor
        · intro h; subst h; exact hb
        · intro h
          rcases fin2_cases b c with h' | h'
          · exact h'
          · subst h'; exact absurd h hnb
    refine ⟨(j, fun k => decide ((Sum.inl (cv b k) : V n) ∈ S)), ?_, hS⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mk_cnd b, hS]
    exact hcnd

theorem a_split {n : ℕ} (hn : 3 ≤ n) :
    a n = ((univ : Finset (Finset (V n))).filter
      (fun S => (Connected S ∧ MinimalDominating S) ∧ (Sum.inr 0 : V n) ∈ S)).card +
    ((univ : Finset (Finset (V n))).filter
      (fun S => (Connected S ∧ MinimalDominating S) ∧ (Sum.inr 1 : V n) ∈ S)).card := by
  unfold a
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases some_apex hn S h.2 h.1 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · rw [Finset.disjoint_filter]
    intro S _ h1 h2
    exact not_both S h1.1.2 h1.1.1 ⟨h1.2, h2.2⟩

theorem card_pairs {n : ℕ} :
    ((univ : Finset (Fin n × (Fin n → Bool))).filter (fun p => cond p.1 p.2)).card =
    ∑ j : Fin n, ((univ : Finset (Fin n → Bool)).filter (fun e => cond j e)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]

lemma pv_eq_iff {n : ℕ} (k j : Fin n) : pv k = j ↔ k = nx j := by
  constructor
  · intro h; rw [← h, nx_pv]
  · intro h; rw [h, pv_nx]

lemma nx_inj {n : ℕ} {k k' : Fin n} (h : nx k = nx k') : k = k' := by
  rw [← pv_nx k, h, pv_nx]

theorem cond_shift {n : ℕ} (j : Fin n) (e : Fin n → Bool) :
    cond (nx j) (fun k => e (pv k)) ↔ cond j e := by
  unfold cond
  have hall : ∀ P : Fin n → Prop, (∀ k, P k) ↔ ∀ k, P (nx k) := by
    intro P
    exact ⟨fun h k => h _, fun h k => by rw [← nx_pv k]; exact h _⟩
  have hex : ∀ P : Fin n → Prop, (∃ k, P k) ↔ ∃ k, P (nx k) := by
    intro P
    exact ⟨fun ⟨k, hk⟩ => ⟨pv k, by rw [nx_pv]; exact hk⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩
  rw [hall, hall (fun k => e (pv k) = true → _), hex]
  simp only [pv_nx]
  have e1 : ∀ k : Fin n, (k ≠ nx j ↔ pv k ≠ j) := fun k => by rw [ne_eq, ne_eq, pv_eq_iff]
  simp only [e1, pv_nx]

theorem card_shift {n : ℕ} (j : Fin n) :
    ((univ : Finset (Fin n → Bool)).filter (fun e => cond j e)).card =
    ((univ : Finset (Fin n → Bool)).filter (fun e => cond (nx j) e)).card := by
  refine Finset.card_bij' (fun e _ => fun k => e (pv k)) (fun e _ => fun k => e (nx k)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact (cond_shift j e).mpr he
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [← cond_shift j]
    simp only [nx_pv]
    exact he
  · intro e _
    funext k; simp only [pv_nx]
  · intro e _
    funext k; simp only [nx_pv]

theorem card_all {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ((univ : Finset (Fin n → Bool)).filter (fun e => cond j e)).card =
    ((univ : Finset (Fin n → Bool)).filter (fun e => cond ⟨0, hn⟩ e)).card := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih (by omega)]
    have : (⟨m + 1, hm⟩ : Fin n) = nx ⟨m, by omega⟩ := by
      apply Fin.ext; rw [nx_val]; simp only; split_ifs <;> omega
    rw [this, ← card_shift]

theorem a_eq {n : ℕ} (hn : 3 ≤ n) :
    a n = 2 * n * ((univ : Finset (Fin n → Bool)).filter (fun e => cond ⟨n - 1, by omega⟩ e)).card := by
  rw [a_split hn, card_b hn, card_b hn, card_pairs]
  rw [Finset.sum_congr rfl (fun j _ => card_all (by omega : 0 < n) j)]
  rw [card_all (by omega : 0 < n) ⟨n - 1, by omega⟩]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring


/-! ### The linear count -/

def GP {n : ℕ} (e : Fin n → Bool) : Prop :=
  (∀ k, e k = true ∨ e (nx k) = true) ∧
  (∀ k, e k = true → (k.val ≠ 0 ∧ e (pv k) = false) ∨ (k.val + 1 ≠ n ∧ e (nx k) = false))

instance {n : ℕ} (e : Fin n → Bool) : Decidable (GP e) := by unfold GP; infer_instance

lemma pv_last {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : pv k = ⟨n - 1, by omega⟩ ↔ k.val = 0 := by
  rw [Fin.ext_iff, pv_val]; simp only; have := k.isLt; split_ifs <;> omega

lemma cond_GP {n : ℕ} (hn : 2 ≤ n) (e : Fin n → Bool) :
    cond ⟨n - 1, by omega⟩ e ↔ GP e ∧ ∃ k, e k = false ∧ k.val ≠ 0 ∧ k.val + 1 ≠ n := by
  unfold cond GP
  have e1 : ∀ k : Fin n, (pv k ≠ ⟨n - 1, by omega⟩ ↔ k.val ≠ 0) := fun k => by rw [ne_eq, pv_last hn]
  have e2 : ∀ k : Fin n, (k ≠ ⟨n - 1, by omega⟩ ↔ k.val + 1 ≠ n) := fun k => by
    rw [ne_eq, Fin.ext_iff]; simp only; have := k.isLt; omega
  simp only [e1, e2]
  tauto

lemma G2_auto {n : ℕ} (hn : 5 ≤ n) (e : Fin n → Bool) (h : GP e) :
    ∃ k, e k = false ∧ k.val ≠ 0 ∧ k.val + 1 ≠ n := by
  by_contra hcon
  push Not at hcon
  have h1 : e ⟨1, by omega⟩ = true := by
    by_contra h'; exact (bool_ne_true _).mp h' |> fun h'' => by
      have := hcon ⟨1, by omega⟩ h'' (by simp); simp at this; omega
  have h2 : e ⟨2, by omega⟩ = true := by
    by_contra h'; exact (bool_ne_true _).mp h' |> fun h'' => by
      have := hcon ⟨2, by omega⟩ h'' (by simp); simp at this; omega
  have h3 : e ⟨3, by omega⟩ = true := by
    by_contra h'; exact (bool_ne_true _).mp h' |> fun h'' => by
      have := hcon ⟨3, by omega⟩ h'' (by simp); simp at this; omega
  have hp : pv (⟨2, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
    apply Fin.ext; rw [pv_val]; simp
  have hx : nx (⟨2, by omega⟩ : Fin n) = ⟨3, by omega⟩ := by
    apply Fin.ext; rw [nx_val]; simp only; split_ifs <;> omega
  rcases h.2 ⟨2, by omega⟩ h2 with ⟨_, h'⟩ | ⟨_, h'⟩
  · rw [hp, h1] at h'; exact absurd h' (by simp)
  · rw [hx, h3] at h'; exact absurd h' (by simp)

def Wn (p : Option Bool) (c : Bool) (q : Option Bool) : Prop :=
  (∀ x, q = some x → c = true ∨ x = true) ∧ (c = true → p = some false ∨ q = some false)

instance (p : Option Bool) (c : Bool) (q : Option Bool) : Decidable (Wn p c q) := by
  unfold Wn; infer_instance

def Wo (a b c : Option Bool) : Prop :=
  match b with
  | none => True
  | some x => Wn a x c

def OKw : (t : ℕ) → Bool → Option Bool → Bool → (Fin t → Bool) → Prop
  | 0, e0, p, c, _ => Wn p c none ∧ (c = true ∨ e0 = true)
  | t + 1, e0, p, c, y => Wn p c (some (y 0)) ∧ OKw t e0 (some c) (y 0) (Fin.tail y)

instance decOKw : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool) (y : Fin t → Bool),
    Decidable (OKw t e0 p c y)
  | 0, _, _, _, _ => instDecidableAnd
  | t + 1, _, _, _, _ => @instDecidableAnd _ _ _ (decOKw t _ _ _ _)

def Qs (t : ℕ) (p : Option Bool) (c : Bool) (y : Fin t → Bool) : ℕ → Option Bool
  | 0 => p
  | 1 => some c
  | k + 2 => if h : k < t then some (y ⟨k, h⟩) else none

def lastv (t : ℕ) (c : Bool) (y : Fin t → Bool) : Bool := if h : t = 0 then c else y ⟨t - 1, by omega⟩

lemma Qs_shift (t : ℕ) (p : Option Bool) (c : Bool) (y : Fin (t + 1) → Bool) (k : ℕ) :
    Qs (t + 1) p c y (k + 1) = Qs t (some c) (y 0) (Fin.tail y) k := by
  match k with
  | 0 => rfl
  | 1 => simp [Qs]
  | m + 2 =>
    simp only [Qs]
    by_cases h : m < t
    · rw [dif_pos (by omega), dif_pos h]; rfl
    · rw [dif_neg (by omega), dif_neg h]

lemma lastv_shift (t : ℕ) (c : Bool) (y : Fin (t + 1) → Bool) :
    lastv (t + 1) c y = lastv t (y 0) (Fin.tail y) := by
  unfold lastv
  by_cases h : t = 0
  · subst h; rfl
  · rw [dif_neg (by omega), dif_neg h]
    simp only [Fin.tail]
    congr 1
    apply Fin.ext; simp only [Fin.val_succ]; omega

lemma forall_le_succ (m : ℕ) (f : ℕ → Prop) : (∀ k ≤ m + 1, f k) ↔ f 0 ∧ ∀ k ≤ m, f (k + 1) := by
  constructor
  · intro h; exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => exact h0
    | succ k => exact h k (by omega)

lemma OKw_iff : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool) (y : Fin t → Bool),
    OKw t e0 p c y ↔ (∀ k ≤ t, Wo (Qs t p c y k) (Qs t p c y (k + 1)) (Qs t p c y (k + 2))) ∧
      (lastv t c y = true ∨ e0 = true) := by
  intro t
  induction t with
  | zero =>
    intro e0 p c y
    simp only [OKw, Nat.le_zero, forall_eq]
    rfl
  | succ t ih =>
    intro e0 p c y
    rw [OKw, ih, forall_le_succ, lastv_shift]
    simp only [Qs_shift]
    have e2 : Qs (t + 1) p c y 2 = some (y 0) := by simp [Qs]
    simp only [Qs] at e2 ⊢
    rw [and_assoc]
    rfl

def Pp {m : ℕ} (e : Fin m → Bool) (k : ℕ) : Option Bool :=
  if h : 1 ≤ k ∧ k - 1 < m then some (e ⟨k - 1, h.2⟩) else none

lemma QsP (t : ℕ) (e : Fin (t + 1) → Bool) (k : ℕ) : Qs t none (e 0) (Fin.tail e) k = Pp e k := by
  match k with
  | 0 => simp [Qs, Pp]
  | 1 => simp only [Qs, Pp]; rw [dif_pos (by omega)]; rfl
  | m + 2 =>
    simp only [Qs, Pp]
    by_cases h : m < t
    · rw [dif_pos h, dif_pos (by omega)]; rfl
    · rw [dif_neg h, dif_neg (by omega)]

lemma Pp_self {m : ℕ} (e : Fin m → Bool) (k : Fin m) : Pp e (k.val + 1) = some (e k) := by
  unfold Pp; rw [dif_pos ⟨by omega, by have := k.isLt; omega⟩]; rfl

lemma GP_win (t : ℕ) (e : Fin (t + 1) → Bool) :
    GP e ↔ (∀ k : Fin (t + 1), Wn (Pp e k.val) (e k) (Pp e (k.val + 2))) ∧
      (e (Fin.last t) = true ∨ e 0 = true) := by
  have hp : ∀ k : Fin (t + 1), Pp e k.val = if k.val = 0 then none else some (e (pv k)) := by
    intro k
    unfold Pp
    split_ifs with h1 h2 h2
    · omega
    · congr 2; apply Fin.ext; rw [pv_val, if_neg h2]
    · rfl
    · exfalso; apply h1; have := k.isLt; omega
  have hq : ∀ k : Fin (t + 1), Pp e (k.val + 2) = if k.val + 1 = t + 1 then none else some (e (nx k)) := by
    intro k
    unfold Pp
    split_ifs with h1 h2 h2
    · omega
    · congr 2; apply Fin.ext; rw [nx_val, if_neg h2]; simp
    · rfl
    · exfalso; apply h1; have := k.isLt; omega
  have hlast : nx (Fin.last t) = 0 := by apply Fin.ext; rw [nx_val]; simp
  unfold GP Wn
  simp only [hp, hq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ⟨fun x hx => ?_, fun hk => ?_⟩, ?_⟩
    · split_ifs at hx with hk
      rw [Option.some.injEq] at hx
      rw [← hx]
      exact h1 k
    · rcases h2 k hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; rw [if_neg ha, hb]
      · right; rw [if_neg ha, hb]
    · have := h1 (Fin.last t); rw [hlast] at this; exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · by_cases hk : k.val + 1 = t + 1
      · have : k = Fin.last t := Fin.ext (by simp; omega)
        subst this; rw [hlast]; exact h2
      · exact (h1 k).1 _ (by rw [if_neg hk])
    · rcases (h1 k).2 hk with h | h
      · split_ifs at h with ha
        rw [Option.some.injEq] at h
        exact Or.inl ⟨ha, h⟩
      · split_ifs at h with ha
        rw [Option.some.injEq] at h
        exact Or.inr ⟨ha, h⟩

lemma GP_chain (t : ℕ) (e : Fin (t + 1) → Bool) : GP e ↔ OKw t (e 0) none (e 0) (Fin.tail e) := by
  rw [GP_win, OKw_iff]
  simp only [QsP]
  have hl : lastv t (e 0) (Fin.tail e) = e (Fin.last t) := by
    unfold lastv
    split_ifs with h
    · subst h; rfl
    · simp only [Fin.tail]; congr 1; apply Fin.ext; simp; omega
  rw [hl]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h k hk
    have := h ⟨k, by omega⟩
    have e1 := Pp_self e ⟨k, by omega⟩
    simp only at e1 this
    rw [e1]; exact this
  · intro h k
    have := h k.val (by have := k.isLt; omega)
    rw [Pp_self e k] at this
    exact this

lemma fibB {m : ℕ} (R : Bool → (Fin m → Bool) → Prop) [∀ c y, Decidable (R c y)] :
    ((univ : Finset (Fin (m + 1) → Bool)).filter (fun x => R (x 0) (Fin.tail x))).card =
      ∑ c : Bool, ((univ : Finset (Fin m → Bool)).filter (fun y => R c y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Bool => x 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  refine Finset.card_bij' (fun y _ => Fin.tail y) (fun y _ => Fin.cons c y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy.2]; exact hy.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp only [Fin.cons_zero, Fin.tail_cons, and_true]
    exact hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hy.2]
    exact Fin.cons_self_tail y
  · intro y _
    exact Fin.tail_cons _ _

def Gf : ℕ → Bool → Option Bool → Bool → ℕ
  | 0, e0, p, c => if Wn p c none ∧ (c = true ∨ e0 = true) then 1 else 0
  | t + 1, e0, p, c => ∑ x : Bool, if Wn p c (some x) then Gf t e0 (some c) x else 0

lemma card_Gf : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool),
    ((univ : Finset (Fin t → Bool)).filter (fun y => OKw t e0 p c y)).card = Gf t e0 p c := by
  intro t
  induction t with
  | zero =>
    intro e0 p c
    rw [Finset.card_filter, Fintype.sum_unique]
    rfl
  | succ t ih =>
    intro e0 p c
    refine (fibB (fun x z => Wn p c (some x) ∧ OKw t e0 (some c) x z)).trans ?_
    show _ = ∑ x : Bool, if Wn p c (some x) then Gf t e0 (some c) x else 0
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [← ih]
      congr 1
      ext z; simp [h]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z _ ⟨h1, _⟩
      exact h h1

lemma Gf_pad : ∀ (t : ℕ) (e0 : Bool) (p : Option Bool) (c : Bool),
    Gf (t + 3) e0 p c = Gf (t + 1) e0 p c + Gf t e0 p c := by
  intro t
  induction t with
  | zero => intro e0 p c; revert e0 p c; decide
  | succ t ih =>
    intro e0 p c
    show (∑ x : Bool, if Wn p c (some x) then Gf (t + 3) e0 (some c) x else 0) =
      (∑ x : Bool, if Wn p c (some x) then Gf (t + 1) e0 (some c) x else 0) +
      (∑ x : Bool, if Wn p c (some x) then Gf t e0 (some c) x else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact ih _ _ _
    · rfl

def gg (n : ℕ) : ℕ := ∑ c : Bool, Gf (n - 1) c none c

lemma gg_pad (n : ℕ) (hn : 4 ≤ n) : gg n = gg (n - 2) + gg (n - 3) := by
  unfold gg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  rw [show t + 4 - 1 = t + 3 by omega, show t + 4 - 2 - 1 = t + 1 by omega,
    show t + 4 - 3 - 1 = t by omega]
  exact Gf_pad t c none c

lemma card_GP (t : ℕ) : ((univ : Finset (Fin (t + 1) → Bool)).filter (fun e => GP e)).card = gg (t + 1) := by
  simp only [GP_chain]
  rw [fibB (fun c z => OKw t c none c z)]
  unfold gg
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_Gf]
  rfl

lemma c3 : ((univ : Finset (Fin 3 → Bool)).filter (fun e => cond (⟨2, by norm_num⟩ : Fin 3) e)).card =
    gg 3 := by decide

lemma c4 : ((univ : Finset (Fin 4 → Bool)).filter (fun e => cond (⟨3, by norm_num⟩ : Fin 4) e)).card =
    gg 4 := by decide

lemma cnt_gg (n : ℕ) (hn : 3 ≤ n) :
    ((univ : Finset (Fin n → Bool)).filter (fun e => cond ⟨n - 1, by omega⟩ e)).card = gg n := by
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · exact c3
    · exact c4
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    rw [← card_GP]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cond_GP (by omega)]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', G2_auto h e h'⟩⟩

theorem a_gg (n : ℕ) (hn : 3 ≤ n) : a n = 2 * n * gg n := by
  rw [a_eq hn, cnt_gg n hn]


/-! ### The generating function -/

theorem arec (m : ℕ) : (a (m + 9) : ℤ) = 2 * a (m + 7) + 2 * a (m + 6) - a (m + 5) - 2 * a (m + 4) - a (m + 3) := by
  rw [a_gg _ (by omega), a_gg _ (by omega), a_gg _ (by omega), a_gg _ (by omega), a_gg _ (by omega),
    a_gg _ (by omega)]
  have e0 := gg_pad (m + 9) (by omega)
  have e2 := gg_pad (m + 7) (by omega)
  have e3 := gg_pad (m + 6) (by omega)
  rw [show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega] at e0
  rw [show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega] at e2
  rw [show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega] at e3
  push_cast
  have e0' : (gg (m + 9) : ℤ) = gg (m + 7) + gg (m + 6) := by exact_mod_cast e0
  have e2' : (gg (m + 7) : ℤ) = gg (m + 5) + gg (m + 4) := by exact_mod_cast e2
  have e3' : (gg (m + 6) : ℤ) = gg (m + 4) + gg (m + 3) := by exact_mod_cast e3
  linear_combination 2 * (((m : ℤ) + 9) * e0' + (4 - ((m : ℤ) + 9)) * e2' + (6 - ((m : ℤ) + 9)) * e3')

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) * (X ^ 3 + X ^ 2 - 1) ^ 2 =
      -2 * X ^ 3 * (4 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 - 9 * X ^ 2 - 8 * X - 3) := by
  have v3 : (a 3 : ℤ) = 6 := by rw [a_gg 3 (by norm_num)]; decide
  have v4 : (a 4 : ℤ) = 16 := by rw [a_gg 4 (by norm_num)]; decide
  have v5 : (a 5 : ℤ) = 30 := by rw [a_gg 5 (by norm_num)]; decide
  have v6 : (a 6 : ℤ) = 36 := by rw [a_gg 6 (by norm_num)]; decide
  have v7 : (a 7 : ℤ) = 70 := by rw [a_gg 7 (by norm_num)]; decide
  have v8 : (a 8 : ℤ) = 96 := by rw [a_gg 8 (by norm_num)]; decide
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) with hA
  have hD : A * (X ^ 3 + X ^ 2 - 1) ^ 2 = A - PowerSeries.C (2 : ℤ) * (A * X ^ 2) -
      PowerSeries.C (2 : ℤ) * (A * X ^ 3) + A * X ^ 4 + PowerSeries.C (2 : ℤ) * (A * X ^ 5) + A * X ^ 6 := by
    simp only [map_ofNat]; ring
  have hN : (-2 * X ^ 3 * (4 * X ^ 5 + 8 * X ^ 4 + 4 * X ^ 3 - 9 * X ^ 2 - 8 * X - 3) : PowerSeries ℤ) =
      PowerSeries.C (6 : ℤ) * X ^ 3 + PowerSeries.C (16 : ℤ) * X ^ 4 + PowerSeries.C (18 : ℤ) * X ^ 5 -
        PowerSeries.C (8 : ℤ) * X ^ 6 - PowerSeries.C (16 : ℤ) * X ^ 7 - PowerSeries.C (8 : ℤ) * X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge k 9 with h | h
  · interval_cases k <;> norm_num only [v3, v4, v5, v6, v7, v8, ite_true, ite_false]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 9 := ⟨k - 9, by omega⟩
    have r := arec m
    simp only [show 2 ≤ m + 9 by omega, show 3 ≤ m + 9 by omega, show 4 ≤ m + 9 by omega,
      show 5 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega, if_true,
      show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega,
      show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega,
      show ¬ (m + 9 < 3) by omega, show ¬ (m + 7 < 3) by omega, show ¬ (m + 6 < 3) by omega,
      show ¬ (m + 5 < 3) by omega, show ¬ (m + 4 < 3) by omega, show ¬ (m + 3 < 3) by omega, if_false,
      show m + 9 - 7 ≠ 0 by omega, show m + 9 - 8 ≠ 0 by omega,
      show 7 ≤ m + 9 by omega, show 8 ≤ m + 9 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 5 ≠ 0 by omega,
      show m + 6 ≠ 0 by omega]
    linear_combination r

theorem result : type_of% @OMA.S_oeis_a381190.main := gf

end OMA.Helpers_a381190

theorem OMA.solution : type_of% @OMA.S_oeis_a381190.main := OMA.Helpers_a381190.result
