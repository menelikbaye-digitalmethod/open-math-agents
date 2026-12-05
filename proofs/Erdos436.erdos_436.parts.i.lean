import FormalConjectures.ErdosProblems.«436»
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
Dietzel's combinatorial proof of Hildebrand's theorem (arXiv:1309.7506).
-/

open Filter Finset

private lemma monoTriangle : ∀ k, 0 < k → ∃ N : ℕ, ∀ edge : ℕ → ℕ → Fin k,
    ∃ i j l, i < j ∧ j < l ∧ l < N ∧ edge i j = edge i l ∧ edge i j = edge j l
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => ⟨3, fun _ => ⟨0, 1, 2, by omega, by omega, by omega,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  | k + 2, _ => by
    obtain ⟨M, hM⟩ := monoTriangle (k + 1) (Nat.succ_pos k)
    refine ⟨(k + 2) * M + 2, fun edge => ?_⟩
    obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := Ico 1 ((k + 2) * M + 2)) (t := (univ : Finset (Fin (k + 2)))) (f := edge 0) (n := M)
      (fun _ _ => mem_univ _) ⟨0, mem_univ _⟩ (by simp)
    set S := (Ico 1 ((k + 2) * M + 2)).filter (edge 0 · = c)
    by_cases h : ∃ j ∈ S, ∃ l ∈ S, j < l ∧ edge j l = c
    · obtain ⟨j, hj, l, hl, hjl, he⟩ := h
      simp only [S, mem_filter, mem_Ico] at hj hl
      exact ⟨0, j, l, hj.1.1, hjl, hl.1.2, hj.2.trans hl.2.symm, hj.2.trans he.symm⟩
    · push Not at h
      obtain ⟨T, hTS, hTM⟩ := exists_subset_card_eq hc
      let e := T.orderEmbOfFin hTM
      let shrink (x : Fin (k + 2)) : Fin (k + 1) :=
        if hx : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
      have hsh : ∀ {x y}, x ≠ c → y ≠ c → shrink x = shrink y → x = y := fun {x y} hx hy hxy => by
        have h1 : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
        have h2 : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
        have hv := congrArg Fin.val hxy
        dsimp [shrink] at hv; split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
      obtain ⟨a, b, d, hab, hbd, hdM, h1, h2⟩ := hM fun a b =>
        if ha : a < M then if hb : b < M then shrink (edge (e ⟨a, ha⟩) (e ⟨b, hb⟩)) else 0 else 0
      have haM : a < M := hab.trans (hbd.trans hdM)
      have hbM : b < M := hbd.trans hdM
      have hmem (i : Fin M) : e i ∈ S := hTS (T.orderEmbOfFin_mem hTM i)
      have hne {u v : ℕ} (hu : u < M) (hv : v < M) (huv : u < v) :
          edge (e ⟨u, hu⟩) (e ⟨v, hv⟩) ≠ c :=
        h _ (hmem ⟨u, hu⟩) _ (hmem ⟨v, hv⟩) (e.strictMono (show (⟨u, hu⟩ : Fin M) < ⟨v, hv⟩ from huv))
      simp only [haM, hbM, hdM, dite_true] at h1 h2
      refine ⟨e ⟨a, haM⟩, e ⟨b, hbM⟩, e ⟨d, hdM⟩,
        e.strictMono (show (⟨a, haM⟩ : Fin M) < ⟨b, hbM⟩ from hab),
        e.strictMono (show (⟨b, hbM⟩ : Fin M) < ⟨d, hdM⟩ from hbd),
        (mem_Ico.mp (mem_filter.mp (hmem ⟨d, hdM⟩)).1).2,
        hsh (hne haM hbM hab) (hne haM hdM (hab.trans hbd)) h1,
        hsh (hne haM hbM hab) (hne hbM hdM hbd) h2⟩

private def fpos : ℕ → ℕ
  | 0 => 0
  | n + 1 => fpos n + (fpos n).factorial

private lemma fpos_strictMono : StrictMono fpos :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_add_of_pos_right (Nat.factorial_pos _)

private lemma fpos_dvd {i j l : ℕ} (hij : i < j) (hjl : j ≤ l) :
    fpos j - fpos i ∣ fpos l - fpos j := by
  induction l, hjl using Nat.le_induction with
  | base => simp
  | succ l hjl ih =>
    have := fpos_strictMono.monotone hjl; have := fpos_strictMono hij
    rw [fpos, show fpos l + (fpos l).factorial - fpos j =
      (fpos l - fpos j) + (fpos l).factorial by omega]
    exact Nat.dvd_add ih (Nat.dvd_factorial (by omega) (by omega))

theorem OMA.solution : type_of% @Erdos436.erdos_436.parts.i := by
  classical
  intro k hk
  let : NeZero k := ⟨by omega⟩
  obtain ⟨M, hM⟩ := monoTriangle k (by omega)
  set N := fpos M
  refine lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
    (eventually_inf_principal.mpr ?_)) (by simp : (N : ℕ∞) < ⊤)
  filter_upwards [eventually_gt_atTop N] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hnz (a : ℕ) (ha0 : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => (not_le_of_gt hap) (Nat.le_of_dvd ha0 h)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  choose e he using fun u : (ZMod p)ˣ => hg u
  dsimp only at he
  let color (a : ℕ) : Fin k :=
    if ha : (a : ZMod p) ≠ 0 then ⟨(e (Units.mk0 _ ha) : ZMod k).val, ZMod.val_lt _⟩ else ⟨0, by omega⟩
  have hpow {a b d : ℕ} (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0)
      (hbd : b = a * d) (hc : color a = color b) : Erdos436.IsPowerResidue k p d := by
    have hmul : (b : ZMod p) = a * d := by rw [hbd, Nat.cast_mul]
    have hd0 : (d : ZMod p) ≠ 0 := fun h => hb (by rw [hmul, h, mul_zero])
    simp only [color, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hc
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp (ZMod.val_injective k hc)
    have hp1 : g ^ e (Units.mk0 _ hb) = g ^ e (Units.mk0 _ ha) * (g ^ q) ^ k := by
      rw [show e (Units.mk0 _ hb) = e (Units.mk0 _ ha) + q * k by linarith,
        zpow_add, zpow_mul, zpow_natCast]
    rw [he, he] at hp1
    have hv := congrArg Units.val hp1
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] at hv
    exact ⟨hd0, (g ^ q : (ZMod p)ˣ), (mul_left_cancel₀ ha (hmul.symm.trans hv)).symm⟩
  obtain ⟨i, j, l, hij, hjl, hlM, h1, h2⟩ := hM fun i j => color (fpos j - fpos i)
  have hi := fpos_strictMono hij; have hj := fpos_strictMono hjl; have hl := fpos_strictMono hlM
  set x := fpos j - fpos i; set y := fpos l - fpos j
  obtain ⟨n, hn⟩ := fpos_dvd hij hjl.le
  change y = x * n at hn
  have hsum : fpos l - fpos i = x + y := by omega
  have hxp := hnz x (by omega) (by omega)
  have hn1 : 1 ≤ n := by by_contra! h; rw [Nat.lt_one_iff.mp h, mul_zero] at hn; omega
  have hrun : 1 ≤ n ∧ ∀ m < 2, Erdos436.IsPowerResidue k p (n + m) := by
    refine ⟨hn1, fun m hm => ?_⟩
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simpa using hpow hxp (hnz y (by omega) (by omega)) hn h2
    · exact hpow hxp (hnz (x + y) (by omega) (by omega)) (by rw [hn, Nat.mul_succ]; omega) (hsum ▸ h1)
  have hny : n ≤ y := hn ▸ Nat.le_mul_of_pos_left n (by omega)
  exact (iInf₂_le n hrun).trans (by exact_mod_cast (by omega : n ≤ N))
