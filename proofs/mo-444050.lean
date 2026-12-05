import OMAStatements.S_mo_444050

namespace OMA.S_mo_444050_Proof

open OMA.S_mo_444050

private lemma fib_eq_sub_two_add_sub_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.fib_add_two]
  simp

private lemma fib_ge_self : ∀ k : ℕ, k ≤ Nat.fib (k + 1)
  | 0 => by simp
  | 1 => by simp
  | 2 => by decide
  | k + 3 => by
    have h1 := fib_ge_self (k + 2)
    have h2 := fib_ge_self (k + 1)
    have hfib : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
      simpa using Nat.fib_add_two (n := k + 2)
    change k + 3 ≤ Nat.fib (k + 4)
    change k + 2 ≤ Nat.fib (k + 3) at h1
    change k + 1 ≤ Nat.fib (k + 2) at h2
    omega

private lemma idx_zero : idx 0 = 0 := by
  simp [idx]

private lemma idx_eq_of_bounds {n k : ℕ} (hk : 1 ≤ k)
    (hlo : Nat.fib (k + 1) ≤ n) (hhi : n < Nat.fib (k + 2)) :
    idx n = k := by
  have hk_le_n : k ≤ n := le_trans (fib_ge_self k) hlo
  have hge : k ≤ idx n := Nat.le_findGreatest hk_le_n hlo
  have hspec : Nat.fib (idx n + 1) ≤ n :=
    Nat.findGreatest_spec (P := fun j => Nat.fib (j + 1) ≤ n) hk_le_n hlo
  by_contra hne
  have hlt : k + 2 ≤ idx n + 1 := by omega
  have hmono : Nat.fib (k + 2) ≤ Nat.fib (idx n + 1) := Nat.fib_mono hlt
  omega

private lemma idx_bounds_of_pos {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ idx n ∧ Nat.fib (idx n + 1) ≤ n ∧ n < Nat.fib (idx n + 2) := by
  have h1 : Nat.fib (1 + 1) ≤ n := by simpa using hn
  have hge1 : 1 ≤ idx n := Nat.le_findGreatest hn h1
  have hlo : Nat.fib (idx n + 1) ≤ n :=
    Nat.findGreatest_spec (P := fun j => Nat.fib (j + 1) ≤ n) hn h1
  have hhi : n < Nat.fib (idx n + 2) := by
    by_contra h
    have hge : Nat.fib (idx n + 2) ≤ n := by omega
    have hlt : idx n < idx n + 1 := Nat.lt_succ_self _
    have hle : idx n + 1 ≤ n := le_trans (fib_ge_self (idx n + 1)) hge
    exact Nat.findGreatest_is_greatest hlt hle hge
  exact ⟨hge1, hlo, hhi⟩

private lemma offset_lt_fib {n : ℕ} (hn : 1 ≤ n) : offset n < Nat.fib (idx n) := by
  obtain ⟨_, hlo, hhi⟩ := idx_bounds_of_pos hn
  have hfib : Nat.fib (idx n + 2) = Nat.fib (idx n) + Nat.fib (idx n + 1) := Nat.fib_add_two
  unfold offset
  omega

private lemma add_offset_eq {n : ℕ} (hn : 1 ≤ n) : Nat.fib (idx n + 1) + offset n = n := by
  obtain ⟨_, hlo, _⟩ := idx_bounds_of_pos hn
  unfold offset
  omega

private lemma idx_add_of_lt {k r : ℕ} (hk : 1 ≤ k) (hr : r < Nat.fib k) :
    idx (Nat.fib (k + 1) + r) = k := by
  apply idx_eq_of_bounds hk (Nat.le_add_right _ _)
  rw [Nat.fib_add_two]
  omega

private lemma offset_add_of_lt {k r : ℕ} (hk : 1 ≤ k) (hr : r < Nat.fib k) :
    offset (Nat.fib (k + 1) + r) = r := by
  unfold offset
  rw [idx_add_of_lt hk hr]
  omega

private def f (k r : ℕ) : ℕ :=
  if r = 0 then 0 else
  r - Nat.fib (idx (r - 1)) +
    if k % 2 = idx (r - 1) % 2 then Nat.fib (k - 2) else 0

private lemma fib_idx_pred_le {r : ℕ} (hr : 1 ≤ r) : Nat.fib (idx (r - 1)) ≤ r := by
  by_cases h1 : r = 1
  · subst h1
    simp [idx_zero]
  · have hpos : 1 ≤ r - 1 := by omega
    obtain ⟨_, hlo, _⟩ := idx_bounds_of_pos hpos
    have hmono : Nat.fib (idx (r - 1)) ≤ Nat.fib (idx (r - 1) + 1) := Nat.fib_mono (by omega)
    omega

private lemma seq_add_eq {k r : ℕ} (hk : 1 ≤ k) (hr : r < Nat.fib k) :
    sequence (Nat.fib (k + 1) + r) = Nat.fib (k + 1) + f k r := by
  have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have hidx := idx_add_of_lt hk hr
  have hoff := offset_add_of_lt hk hr
  unfold sequence f
  rw [hidx, hoff]
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · have hne : ¬ (Nat.fib (k + 1) + r = 0 ∨ r = 0) := by omega
    rw [if_neg hne, if_neg hr0]
    have hle := fib_idx_pred_le (by omega : 1 ≤ r)
    omega

private lemma k_ge_three_of_pos_lt_fib {k r : ℕ} (hr1 : 1 ≤ r) (hr : r < Nat.fib k) :
    3 ≤ k := by
  match k with
  | 0 => simp at hr
  | 1 => simp at hr; omega
  | 2 => simp at hr; omega
  | k + 3 => omega

private lemma idx_pred_le_sub_two {k r : ℕ} (hr1 : 1 ≤ r) (hr : r < Nat.fib k) :
    idx (r - 1) ≤ k - 2 := by
  have hk3 : 3 ≤ k := k_ge_three_of_pos_lt_fib hr1 hr
  by_cases h1 : r = 1
  · subst h1
    simp [idx_zero]
  · have hpos : 1 ≤ r - 1 := by omega
    obtain ⟨_, hlo, _⟩ := idx_bounds_of_pos hpos
    by_contra hgt
    have hle : k ≤ idx (r - 1) + 1 := by omega
    have hmono : Nat.fib k ≤ Nat.fib (idx (r - 1) + 1) := Nat.fib_mono hle
    omega

private lemma base_eq_one_of_idx_zero {r : ℕ} (hr1 : 1 ≤ r) (hj0 : idx (r - 1) = 0) :
    r = 1 ∧ r - Nat.fib (idx (r - 1)) = 1 := by
  have hr_eq : r = 1 := by
    by_contra hne
    have hpos : 1 ≤ r - 1 := by omega
    obtain ⟨hge1, _, _⟩ := idx_bounds_of_pos hpos
    omega
  subst hr_eq
  simp [idx_zero]

private lemma base_bounds_of_idx_pos {r : ℕ} (hr1 : 1 ≤ r) (hj : 1 ≤ idx (r - 1)) :
    Nat.fib (idx (r - 1) - 1) + 1 ≤ r - Nat.fib (idx (r - 1)) ∧
    r - Nat.fib (idx (r - 1)) ≤ Nat.fib (idx (r - 1) + 1) := by
  have hpos : 1 ≤ r - 1 := by
    by_contra h
    have hr_eq : r = 1 := by omega
    subst hr_eq
    simp [idx_zero] at hj
  obtain ⟨_, hlo, hhi⟩ := idx_bounds_of_pos hpos
  have hfib1 : Nat.fib (idx (r - 1) + 1) = Nat.fib (idx (r - 1) - 1) + Nat.fib (idx (r - 1)) := by
    have := fib_eq_sub_two_add_sub_one (n := idx (r - 1) + 1) (by omega)
    simpa [Nat.add_sub_cancel] using this
  have hfib2 : Nat.fib (idx (r - 1) + 2) = Nat.fib (idx (r - 1)) + Nat.fib (idx (r - 1) + 1) :=
    Nat.fib_add_two
  omega

private lemma f_lt {k r : ℕ} (hr : r < Nat.fib k) : f k r < Nat.fib k := by
  by_cases hr0 : r = 0
  · subst hr0
    simpa [f] using hr
  · have hr1 : 1 ≤ r := by omega
    have hk3 : 3 ≤ k := k_ge_three_of_pos_lt_fib hr1 hr
    have hj_le : idx (r - 1) ≤ k - 2 := idx_pred_le_sub_two hr1 hr
    unfold f
    rw [if_neg hr0]
    by_cases hpar : k % 2 = idx (r - 1) % 2
    · rw [if_pos hpar]
      by_cases hj_top : idx (r - 1) = k - 2
      · have hle : Nat.fib (idx (r - 1)) ≤ r := fib_idx_pred_le hr1
        rw [hj_top] at hle ⊢
        omega
      · have hj_le4 : idx (r - 1) ≤ k - 4 := by omega
        by_cases hj0 : idx (r - 1) = 0
        · obtain ⟨_, hbase⟩ := base_eq_one_of_idx_zero hr1 hj0
          have hk4 : 4 ≤ k := by omega
          have hfibk := fib_eq_sub_two_add_sub_one (n := k) (by omega)
          have hfib3_eq : Nat.fib 3 = 2 := by decide
          have hfib3 : Nat.fib 3 ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
          omega
        · obtain ⟨_, hub⟩ := base_bounds_of_idx_pos hr1 (by omega)
          have hk5 : 5 ≤ k := by omega
          have hfibk := fib_eq_sub_two_add_sub_one (n := k) (by omega)
          have hfib_km1 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) := by
            have := fib_eq_sub_two_add_sub_one (n := k - 1) (by omega)
            have h1 : k - 1 - 2 = k - 3 := by omega
            have h2 : k - 1 - 1 = k - 2 := by omega
            rw [h1, h2] at this
            exact this
          have hmono : Nat.fib (idx (r - 1) + 1) ≤ Nat.fib (k - 3) := Nat.fib_mono (by omega)
          have hpos : 1 ≤ Nat.fib (k - 2) := Nat.fib_pos.mpr (by omega)
          omega
    · rw [if_neg hpar]
      have hj_le3 : idx (r - 1) ≤ k - 3 := by omega
      have hfib_le : Nat.fib (k - 2) < Nat.fib k := by
        have hfibk := fib_eq_sub_two_add_sub_one (n := k) (by omega)
        have hpos : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
        omega
      by_cases hj0 : idx (r - 1) = 0
      · obtain ⟨_, hbase⟩ := base_eq_one_of_idx_zero hr1 hj0
        have hpos : 1 ≤ Nat.fib (k - 2) := Nat.fib_pos.mpr (by omega)
        omega
      · obtain ⟨_, hub⟩ := base_bounds_of_idx_pos hr1 (by omega)
        have hmono : Nat.fib (idx (r - 1) + 1) ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
        omega

private lemma f_pos_of_pos {k r : ℕ} (hr1 : 1 ≤ r) : 1 ≤ f k r := by
  unfold f
  rw [if_neg (by omega)]
  by_cases hj0 : idx (r - 1) = 0
  · obtain ⟨_, hbase⟩ := base_eq_one_of_idx_zero hr1 hj0
    omega
  · obtain ⟨hlb, _⟩ := base_bounds_of_idx_pos hr1 (by omega)
    omega

private lemma f_le_fib_sub_two_of_ne_par {k r : ℕ} (hr1 : 1 ≤ r) (hr : r < Nat.fib k)
    (hpar : k % 2 ≠ idx (r - 1) % 2) :
    f k r ≤ Nat.fib (k - 2) := by
  have hk3 : 3 ≤ k := k_ge_three_of_pos_lt_fib hr1 hr
  have hj_le : idx (r - 1) ≤ k - 2 := idx_pred_le_sub_two hr1 hr
  have hj_le3 : idx (r - 1) ≤ k - 3 := by omega
  unfold f
  rw [if_neg (by omega), if_neg hpar]
  by_cases hj0 : idx (r - 1) = 0
  · obtain ⟨_, hbase⟩ := base_eq_one_of_idx_zero hr1 hj0
    have hpos : 1 ≤ Nat.fib (k - 2) := Nat.fib_pos.mpr (by omega)
    omega
  · obtain ⟨_, hub⟩ := base_bounds_of_idx_pos hr1 (by omega)
    have hmono : Nat.fib (idx (r - 1) + 1) ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
    omega

private lemma fib_sub_two_lt_f_of_eq_par {k r : ℕ} (hr1 : 1 ≤ r)
    (hpar : k % 2 = idx (r - 1) % 2) :
    Nat.fib (k - 2) < f k r := by
  unfold f
  rw [if_neg (by omega), if_pos hpar]
  by_cases hj0 : idx (r - 1) = 0
  · obtain ⟨_, hbase⟩ := base_eq_one_of_idx_zero hr1 hj0
    omega
  · obtain ⟨hlb, _⟩ := base_bounds_of_idx_pos hr1 (by omega)
    omega

private lemma base_lt_of_idx_lt_same_par {r1 r2 : ℕ} (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (hlt : idx (r1 - 1) < idx (r2 - 1))
    (hpar : idx (r1 - 1) % 2 = idx (r2 - 1) % 2) :
    r1 - Nat.fib (idx (r1 - 1)) < r2 - Nat.fib (idx (r2 - 1)) := by
  have hgap : idx (r1 - 1) + 2 ≤ idx (r2 - 1) := by omega
  have hj2_pos : 1 ≤ idx (r2 - 1) := by omega
  obtain ⟨hlb2, _⟩ := base_bounds_of_idx_pos hr2 hj2_pos
  by_cases hj1_0 : idx (r1 - 1) = 0
  · obtain ⟨_, hbase1⟩ := base_eq_one_of_idx_zero hr1 hj1_0
    have hpos : 1 ≤ Nat.fib (idx (r2 - 1) - 1) := Nat.fib_pos.mpr (by omega)
    omega
  · obtain ⟨_, hub1⟩ := base_bounds_of_idx_pos hr1 (by omega)
    have hmono : Nat.fib (idx (r1 - 1) + 1) ≤ Nat.fib (idx (r2 - 1) - 1) :=
      Nat.fib_mono (by omega)
    omega

private lemma f_inj {k r1 r2 : ℕ} (hr1 : r1 < Nat.fib k) (hr2 : r2 < Nat.fib k)
    (heq : f k r1 = f k r2) : r1 = r2 := by
  have hf0 : f k 0 = 0 := by simp [f]
  by_cases h1 : r1 = 0
  · subst h1
    by_contra h2
    have hpos := f_pos_of_pos (k := k) (r := r2) (by omega)
    rw [hf0] at heq
    omega
  · by_cases h2 : r2 = 0
    · subst h2
      have hpos := f_pos_of_pos (k := k) (r := r1) (by omega)
      rw [hf0] at heq
      omega
    · have hr1_pos : 1 ≤ r1 := by omega
      have hr2_pos : 1 ≤ r2 := by omega
      have hpar_eq : idx (r1 - 1) % 2 = idx (r2 - 1) % 2 := by
        by_contra hne
        by_cases hp1 : k % 2 = idx (r1 - 1) % 2
        · have hp2 : k % 2 ≠ idx (r2 - 1) % 2 := by omega
          have hgt := fib_sub_two_lt_f_of_eq_par (k := k) hr1_pos hp1
          have hle := f_le_fib_sub_two_of_ne_par hr2_pos hr2 hp2
          omega
        · have hp2 : k % 2 = idx (r2 - 1) % 2 := by omega
          have hle := f_le_fib_sub_two_of_ne_par hr1_pos hr1 hp1
          have hgt := fib_sub_two_lt_f_of_eq_par (k := k) hr2_pos hp2
          omega
      have hbase_eq : r1 - Nat.fib (idx (r1 - 1)) = r2 - Nat.fib (idx (r2 - 1)) := by
        unfold f at heq
        rw [if_neg h1, if_neg h2] at heq
        by_cases hp : k % 2 = idx (r1 - 1) % 2
        · have hp2 : k % 2 = idx (r2 - 1) % 2 := by omega
          rw [if_pos hp, if_pos hp2] at heq
          omega
        · have hp2 : k % 2 ≠ idx (r2 - 1) % 2 := by omega
          rw [if_neg hp, if_neg hp2] at heq
          omega
      have hidx_eq : idx (r1 - 1) = idx (r2 - 1) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := base_lt_of_idx_lt_same_par hr1_pos hr2_pos hlt hpar_eq
          omega
        · have := base_lt_of_idx_lt_same_par hr2_pos hr1_pos hgt hpar_eq.symm
          omega
      have hle1 := fib_idx_pred_le hr1_pos
      have hle2 := fib_idx_pred_le hr2_pos
      rw [hidx_eq] at hbase_eq hle1
      omega

private lemma nat_pigeonhole : ∀ n : ℕ, ∀ g : ℕ → ℕ,
    (∀ x < n, g x < n) →
    (∀ x < n, ∀ y < n, g x = g y → x = y) →
    ∀ y < n, ∃ x < n, g x = y
  | 0, _, _, _, _, hy => by omega
  | n + 1, g, hlt, hinj, y, hy => by
    by_cases hgn_y : g n = y
    · exact ⟨n, by omega, hgn_y⟩
    · let g' : ℕ → ℕ := fun x => if g x = n then g n else g x
      have hlt' : ∀ x < n, g' x < n := by
        intro x hx
        dsimp [g']
        split_ifs with hxn
        · have hne : g n ≠ n := by
            intro h
            have := hinj x (by omega) n (by omega) (by omega)
            omega
          have := hlt n (by omega)
          omega
        · have := hlt x (by omega)
          omega
      have hinj' : ∀ x1 < n, ∀ x2 < n, g' x1 = g' x2 → x1 = x2 := by
        intro x1 hx1 x2 hx2 heq
        dsimp [g'] at heq
        split_ifs at heq with h1 h2 h2
        · exact hinj x1 (by omega) x2 (by omega) (by omega)
        · have := hinj n (by omega) x2 (by omega) heq
          omega
        · have := hinj x1 (by omega) n (by omega) heq
          omega
        · exact hinj x1 (by omega) x2 (by omega) heq
      by_cases hyn : y = n
      · have hgn_lt : g n < n := by
          have := hlt n (by omega)
          omega
        obtain ⟨x, hx, hgx'⟩ := nat_pigeonhole n g' hlt' hinj' (g n) hgn_lt
        refine ⟨x, by omega, ?_⟩
        dsimp [g'] at hgx'
        split_ifs at hgx' with hxn
        · omega
        · have := hinj x (by omega) n (by omega) hgx'
          omega
      · have hy_lt : y < n := by omega
        obtain ⟨x, hx, hgx'⟩ := nat_pigeonhole n g' hlt' hinj' y hy_lt
        refine ⟨x, by omega, ?_⟩
        dsimp [g'] at hgx'
        split_ifs at hgx' with hxn
        · omega
        · exact hgx'

private lemma f_surj {k r : ℕ} (hr : r < Nat.fib k) :
    ∃ r0 < Nat.fib k, f k r0 = r :=
  nat_pigeonhole (Nat.fib k) (f k) (fun _ hx => f_lt hx) (fun _ hx _ hy h => f_inj hx hy h) r hr

private lemma seq_zero : sequence 0 = 0 := by
  simp [sequence]

private lemma seq_pos_and_idx {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ sequence n ∧ idx (sequence n) = idx n := by
  obtain ⟨hk, _, _⟩ := idx_bounds_of_pos hn
  have hoff := offset_lt_fib hn
  have heq : sequence n = Nat.fib (idx n + 1) + f (idx n) (offset n) := by
    have := seq_add_eq hk hoff
    rwa [add_offset_eq hn] at this
  have hflt : f (idx n) (offset n) < Nat.fib (idx n) := f_lt hoff
  have hpos : 1 ≤ Nat.fib (idx n + 1) := Nat.fib_pos.mpr (by omega)
  refine ⟨by omega, ?_⟩
  rw [heq]
  exact idx_add_of_lt hk hflt

private theorem main_bijective : Function.Bijective sequence := by
  constructor
  · intro a b hab
    by_cases ha : a = 0
    · subst ha
      by_contra hb
      have hpos := (seq_pos_and_idx (by omega : 1 ≤ b)).1
      rw [seq_zero] at hab
      omega
    · by_cases hb : b = 0
      · subst hb
        have hpos := (seq_pos_and_idx (by omega : 1 ≤ a)).1
        rw [seq_zero] at hab
        omega
      · have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        have hidx : idx a = idx b := by
          have ha_i := (seq_pos_and_idx ha1).2
          have hb_i := (seq_pos_and_idx hb1).2
          rw [hab] at ha_i
          omega
        set k := idx a
        have hk : 1 ≤ k := (idx_bounds_of_pos ha1).1
        have hka : offset a < Nat.fib k := offset_lt_fib ha1
        have hkb : offset b < Nat.fib k := by
          have := offset_lt_fib hb1
          rwa [← hidx] at this
        have hadda : Nat.fib (k + 1) + offset a = a := add_offset_eq ha1
        have haddb : Nat.fib (k + 1) + offset b = b := by
          have := add_offset_eq hb1
          rwa [← hidx] at this
        have hseqa : sequence a = Nat.fib (k + 1) + f k (offset a) := by
          have := seq_add_eq hk hka
          rwa [hadda] at this
        have hseqb : sequence b = Nat.fib (k + 1) + f k (offset b) := by
          have := seq_add_eq hk hkb
          rwa [haddb] at this
        have hfeq : f k (offset a) = f k (offset b) := by omega
        have hoff_eq : offset a = offset b := f_inj hka hkb hfeq
        omega
  · intro y
    by_cases hy : y = 0
    · subst hy
      exact ⟨0, seq_zero⟩
    · have hy1 : 1 ≤ y := by omega
      obtain ⟨hk, _, _⟩ := idx_bounds_of_pos hy1
      have hoff := offset_lt_fib hy1
      obtain ⟨r0, hr0, hfr0⟩ := f_surj hoff
      refine ⟨Nat.fib (idx y + 1) + r0, ?_⟩
      rw [seq_add_eq hk hr0, hfr0, add_offset_eq hy1]

end OMA.S_mo_444050_Proof

theorem OMA.solution : type_of% @OMA.S_mo_444050.main :=
  OMA.S_mo_444050_Proof.main_bijective
