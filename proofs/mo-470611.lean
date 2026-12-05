import OMAStatements.S_mo_470611

namespace Proof_S_mo_470611

open scoped BigOperators

private def weight (b : Bool) : ℤ := if b then 1 else 0

private lemma crt {ι : Type} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (a : (i : ι) → ZMod (p i)) :
    ∃ x : ℤ, ∀ i, (x : ZMod (p i)) = a i := by
  classical
  let z := Nat.chineseRemainderOfFinset (fun i => (a i).val) p Finset.univ
    (fun i _ => (hp i).ne') (fun i _ j _ hij => hc hij)
  refine ⟨(z.val : ℤ), fun i => ?_⟩
  let _ : NeZero (p i) := ⟨(hp i).ne'⟩
  have h := z.property i (Finset.mem_univ i)
  have hi : ((z.val : ℤ) : ZMod (p i)) = (((a i).val : ℤ) : ZMod (p i)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (Int.natCast_modEq_iff.2 h)
  simpa using hi

private def indices {α : Type} [DecidableEq α] (s : Fin 4 → α) (a : α) : Finset (Fin 4) :=
  Finset.univ.filter fun i => s i = a

private def ratio {α : Type} [DecidableEq α] (s : Fin 4 → α) (b : Fin 4 → Bool)
    (p : ℕ) [Fact p.Prime] (a : α) : ZMod p :=
  (∑ i ∈ indices s a, (weight (b i) : ZMod p)) / ((indices s a).card : ZMod p)

private lemma cancelByFibers {α : Type} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (hp : 4 < p) (s : Fin 4 → α) (b : Fin 4 → Bool)
    (x : Fin 4 → ZMod p) (hx : ∀ i j, s i = s j → x i = x j) :
    (∑ i, (-ratio s b p (s i) * x i + (weight (b i) : ZMod p) * x i)) = 0 := by
  classical
  let g := fun i => -ratio s b p (s i) * x i + (weight (b i) : ZMod p) * x i
  change (∑ i, g i) = 0
  rw [← Finset.sum_fiberwise Finset.univ s g]
  apply Finset.sum_eq_zero
  intro a _
  change (∑ i ∈ indices s a, g i) = 0
  by_cases he : (indices s a).Nonempty
  · obtain ⟨j, hj⟩ := he
    have hsj := (Finset.mem_filter.mp hj).2
    have hcard : (indices s a).card ≤ 4 := by
      simpa using Finset.card_le_card (show indices s a ⊆ Finset.univ from Finset.subset_univ _)
    have hn : ((indices s a).card : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (not_le_of_gt (lt_of_le_of_lt hcard hp))
        (Nat.le_of_dvd (Finset.card_pos.mpr ⟨j, hj⟩) h)
    calc
      (∑ i ∈ indices s a, g i) =
          ∑ i ∈ indices s a, (-ratio s b p a + (weight (b i) : ZMod p)) * x j := by
        apply Finset.sum_congr rfl
        intro i hi
        have hsi := (Finset.mem_filter.mp hi).2
        have hij := hx i j (hsi.trans hsj.symm)
        simp only [g, hsi, hij, add_mul]
      _ = 0 := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        unfold ratio
        field_simp
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]

private def level (q : ℕ) (x : Fin 4 → ℤ) : ℕ :=
  (Finset.univ.image fun i => (x i : ZMod q)).card

private lemma level_le_four (q : ℕ) (x : Fin 4 → ℤ) : level q x ≤ 4 := by
  classical
  simpa [level] using Finset.card_image_le (s := (Finset.univ : Finset (Fin 4)))
    (f := fun i => (x i : ZMod q))

private lemma same_of_level {q q' : ℕ} (hd : q ∣ q') (x : Fin 4 → ℤ) :
    level q x ≤ level q' x ∧
    (level q x = level q' x →
      ∀ i j, (x i : ZMod q) = (x j : ZMod q) → (x i : ZMod q') = (x j : ZMod q')) := by
  classical
  let g := ZMod.castHom hd (ZMod q)
  let S : Finset (ZMod q') := Finset.univ.image fun i => (x i : ZMod q')
  have hs : S.image g = Finset.univ.image (fun i => (x i : ZMod q)) := by
    rw [Finset.image_image]
    simp [Function.comp_def, g]
  have hl : level q x = (S.image g).card := by rw [hs]; rfl
  have hl' : level q' x = S.card := rfl
  rw [hl, hl']
  refine ⟨Finset.card_image_le, fun he i j hij => ?_⟩
  apply Finset.injOn_of_card_image_eq he (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simpa [g] using hij

private def avoids (k q : ℕ) (f : ℤ → ℤ) : Prop :=
  ∀ (x : Fin 4 → ℤ) (b : Fin 4 → Bool), level q x ≤ k →
    ∀ z : ℤ, 1 ≤ z → z ≤ 4 →
      ¬ (∑ i, (f (x i) + weight (b i) * x i)) ≡ z [ZMOD (q : ℤ)]

-- The Haight–Ruzsa construction assigns a fresh prime to each pattern of old
-- residues and choices of endpoints. At equal levels, all indices in each
-- old residue class have the same new residue, so their contributions cancel.
-- See https://arxiv.org/abs/1601.04146, Section 4.
private lemma lift (k q : ℕ) (hq : 0 < q) (f : ℤ → ℤ) (hf : avoids k q f) :
    ∃ q' : ℕ, 5 ≤ q' ∧ ∃ f' : ℤ → ℤ, avoids (k + 1) q' f' := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let T := (Fin 4 → ZMod q) × (Fin 4 → Bool)
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let j (t : T) : ℕ := q + 5 + (e t).val
  let P (t : T) : ℕ := Nat.nth Nat.Prime (j t)
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hP : ∀ t, (P t).Prime := fun t =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j t)
  have hlarge : ∀ t, q + 5 ≤ P t := by
    intro t
    exact (Nat.le_add_right _ _).trans (hmono.id_le (j t))
  have hinj : Function.Injective P := by
    intro s t h
    apply e.injective
    apply Fin.ext
    have hh := hmono.injective h
    change q + 5 + (e s).val = q + 5 + (e t).val at hh
    omega
  let p : Option T → ℕ := fun t => t.elim q P
  have hp : ∀ t, 0 < p t := by
    intro t
    cases t with
    | none => exact hq
    | some t => exact (hP t).pos
  have hc : Pairwise (fun s t => (p s).Coprime (p t)) := by
    intro s t hst
    cases s with
    | none =>
      cases t with
      | none => exact (hst rfl).elim
      | some t =>
        rw [Nat.coprime_comm]
        apply (hP t).coprime_iff_not_dvd.mpr
        intro h
        have := Nat.le_of_dvd hq h
        have := hlarge t
        omega
    | some s =>
      cases t with
      | none =>
        apply (hP s).coprime_iff_not_dvd.mpr
        intro h
        have := Nat.le_of_dvd hq h
        have := hlarge s
        omega
      | some t =>
        exact (hP s).coprime_iff_not_dvd.mpr fun h =>
          hst (congrArg some (hinj (((Nat.dvd_prime (hP t)).mp h).resolve_left (hP s).ne_one)))
  let q' := ∏ t, p t
  have hd (t : Option T) : p t ∣ q' := Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  have hpos : 0 < q' := Finset.prod_pos fun t _ => hp t
  have hlarge' : 5 ≤ q' := by
    let t : T := (fun _ => 0, fun _ => false)
    have h := Nat.le_of_dvd hpos (hd (some t))
    change P t ≤ q' at h
    have := hlarge t
    omega
  let val (x : ℤ) (t : Option T) : ZMod (p t) :=
    match t with
    | none => (f x : ZMod q)
    | some t =>
      -(@ratio (ZMod q) _ t.1 t.2 (P t) ⟨hP t⟩ (x : ZMod q)) * (x : ZMod (P t))
  choose f' hf' using fun x : ℤ => crt p hp hc (val x)
  refine ⟨q', hlarge', f', ?_⟩
  intro x b hlev z hz1 hz4 hz
  have hdq : q ∣ q' := hd none
  rcases same_of_level hdq x with ⟨hle, he⟩
  by_cases h : level q x ≤ k
  · apply hf x b h z hz1 hz4
    have hzq := (ZMod.intCast_eq_intCast_iff _ _ q).2
      (Int.ModEq.of_dvd (by exact_mod_cast hdq) hz)
    have hcast (i : Fin 4) : (f' (x i) : ZMod q) = (f (x i) : ZMod q) :=
      hf' (x i) none
    apply (ZMod.intCast_eq_intCast_iff _ _ _).1
    push_cast at hzq ⊢
    simpa only [hcast] using hzq
  · have hlevels : level q x = level q' x := by omega
    let t : T := (fun i => (x i : ZMod q), b)
    have hPgt : 4 < P t := by have := hlarge t; omega
    let _ : Fact (P t).Prime := ⟨hP t⟩
    have hs (i j : Fin 4) (hij : t.1 i = t.1 j) :
        (x i : ZMod (P t)) = (x j : ZMod (P t)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).2 <|
        Int.ModEq.of_dvd (by exact_mod_cast hd (some t))
          ((ZMod.intCast_eq_intCast_iff _ _ _).1 (he hlevels i j hij))
    have hzP := (ZMod.intCast_eq_intCast_iff _ _ (P t)).2
      (Int.ModEq.of_dvd (by exact_mod_cast hd (some t)) hz)
    have hcast (i : Fin 4) :
        (f' (x i) : ZMod (P t)) =
          -ratio t.1 b (P t) (t.1 i) * (x i : ZMod (P t)) :=
      hf' (x i) (some t)
    push_cast at hzP
    rw [show (∑ i, ((f' (x i) : ZMod (P t)) + (weight (b i) : ZMod (P t)) *
        (x i : ZMod (P t)))) = 0 by
      simp only [hcast]
      exact cancelByFibers hPgt t.1 b (fun i => (x i : ZMod (P t))) hs] at hzP
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd z (P t)).mp hzP.symm
    have hle' := Int.le_of_dvd (by omega : 0 < z) hdvd
    omega

private lemma modularBasis :
    ∃ q : ℕ, 5 ≤ q ∧ ∃ f : ℤ → ℤ, avoids 4 q f := by
  suffices ∀ k : ℕ, ∃ q : ℕ, 5 ≤ q ∧ ∃ f : ℤ → ℤ, avoids k q f from this 4
  intro k
  induction k with
  | zero =>
    refine ⟨5, by decide, fun _ => 0, ?_⟩
    intro x b h
    have hpos : 0 < level 5 x := by
      apply Finset.card_pos.mpr
      exact ⟨(x 0 : ZMod 5), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    omega
  | succ k ih =>
    obtain ⟨q, hq, f, hf⟩ := ih
    exact lift k q (by omega) f hf


private def digit (q x : ℤ) : ℕ → ℤ
  | 0 => x % q
  | j + 1 => digit q (x / q) j

private lemma digitCons {q a b : ℤ} (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q) :
    digit q (a + q * b) 0 = a ∧
    ∀ j : ℕ, digit q (a + q * b) (j + 1) = digit q b j := by
  constructor
  · exact (Int.add_mul_emod_self_left a q b).trans (Int.emod_eq_of_lt ha ha')
  · intro j
    change digit q ((a + q * b) / q) j = _
    rw [Int.add_mul_ediv_left _ _ hq.ne', Int.ediv_eq_zero_of_lt ha ha', zero_add]

-- Allow one digit outside the modular set. In the difference construction,
-- this digit absorbs a borrow that cannot pass through a maximal upper part.
private def fits (q : ℤ) (good : ℤ → Prop) (n : ℕ) (x : ℤ) : Prop :=
  0 ≤ x ∧ x < q ^ n ∧ ∃ e : ℕ, ∀ j : ℕ, j < n → j ≠ e → good (digit q x j)

private lemma consBounds {q a b : ℤ} {n : ℕ} (hq : 0 < q)
    (ha : 0 ≤ a) (ha' : a < q) (hb : 0 ≤ b) (hb' : b < q ^ n) :
    0 ≤ a + q * b ∧ a + q * b < q ^ (n + 1) := by
  refine ⟨add_nonneg ha (mul_nonneg hq.le hb), ?_⟩
  calc
    a + q * b < q + q * b := add_lt_add_left ha' _
    _ = (b + 1) * q := by ring
    _ ≤ q ^ n * q := mul_le_mul_of_nonneg_right (by omega) hq.le
    _ = q ^ (n + 1) := (pow_succ _ _).symm

private lemma fitsCons {q a b : ℤ} {good : ℤ → Prop} {n : ℕ}
    (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q) (hga : good a) (hb : fits q good n b) :
    fits q good (n + 1) (a + q * b) := by
  obtain ⟨hb, hb', e, he⟩ := hb
  obtain ⟨hlo, hhi⟩ := consBounds hq ha ha' hb hb'
  refine ⟨hlo, hhi, e + 1, fun j hj hj' => ?_⟩
  rcases j with _ | j
  · rwa [(digitCons hq ha ha').1]
  · rw [(digitCons hq ha ha').2]
    exact he j (by omega) (by omega)

private lemma fitsEnd {q a b : ℤ} {good : ℤ → Prop} {n : ℕ}
    (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q) (hb : 0 ≤ b) (hb' : b < q ^ n)
    (hgood : ∀ j < n, good (digit q b j)) :
    fits q good (n + 1) (a + q * b) := by
  obtain ⟨hlo, hhi⟩ := consBounds hq ha ha' hb hb'
  refine ⟨hlo, hhi, 0, fun j hj hj' => ?_⟩
  rcases j with _ | j
  · exact (hj' rfl).elim
  · rw [(digitCons hq ha ha').2]
    exact hgood j (by omega)

private lemma digitZero {q : ℤ} (j : ℕ) : digit q 0 j = 0 := by
  induction j with
  | zero => simp [digit]
  | succ j ih => simpa [digit] using ih

private lemma digitMax {q : ℤ} (hq : 0 < q) {n j : ℕ} (hj : j < n) :
    digit q (q ^ n - 1) j = q - 1 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have h : q ^ (n + 1) - 1 = (q - 1) + q * (q ^ n - 1) := by
      rw [pow_succ]
      ring
    rw [h]
    rcases j with _ | j
    · exact (digitCons hq (by omega : 0 ≤ q - 1) (by omega : q - 1 < q)).1
    · rw [(digitCons hq (by omega : 0 ≤ q - 1) (by omega : q - 1 < q)).2]
      exact ih (by omega)

private lemma exactDigits {q : ℤ} (hq : 0 < q) {good : ℤ → Prop}
    (h0 : good 0) (hlast : good (q - 1))
    (hcover : ∀ d : ℤ, ∃ a b : ℤ, (0 ≤ a ∧ a < q ∧ good a) ∧
      (0 ≤ b ∧ b < q ∧ good b) ∧ a - b ≡ d [ZMOD q])
    (n : ℕ) {d : ℤ} (hd : 0 ≤ d) (hd' : d < q ^ n) :
    ∃ x y, fits q good n x ∧ fits q good n y ∧ x - y = d := by
  induction n generalizing d with
  | zero =>
    simp only [pow_zero] at hd'
    have hh : fits q good 0 0 := ⟨le_rfl, by norm_num, 0, by omega⟩
    exact ⟨0, 0, hh, hh, by omega⟩
  | succ n ih =>
    let D := d / q
    let t := d % q
    have hD : 0 ≤ D := Int.ediv_nonneg hd hq.le
    have hD' : D < q ^ n := Int.ediv_lt_of_lt_mul hq (by simpa only [pow_succ] using hd')
    have ht : 0 ≤ t := Int.emod_nonneg _ hq.ne'
    have ht' : t < q := Int.emod_lt_of_pos _ hq
    have heq : t + q * D = d := Int.emod_add_mul_ediv _ _
    have hpow : 0 < q ^ n := pow_pos hq _
    by_cases htop : D = q ^ n - 1
    · refine ⟨t + q * D, 0 + q * 0, ?_, ?_, ?_⟩
      · apply fitsEnd hq ht ht' hD hD'
        intro j hj
        rw [htop, digitMax hq hj]
        exact hlast
      · apply fitsEnd hq le_rfl hq le_rfl hpow
        intro j _
        simpa only [digitZero] using h0
      · rw [heq]
        ring
    · obtain ⟨a, b, ⟨ha, ha', hga⟩, ⟨hb, hb', hgb⟩, hm⟩ := hcover d
      change (a - b) % q = t at hm
      let H := D + if a - b < 0 then 1 else 0
      have hH : 0 ≤ H := by dsimp [H]; split <;> omega
      have hH' : H < q ^ n := by dsimp [H]; split <;> omega
      have hab : (a - b) + q * H = d := by
        by_cases hneg : a - b < 0
        · have hrem : (a - b + q) % q = (a - b) % q := by simp
          rw [Int.emod_eq_of_lt (by omega : 0 ≤ a - b + q)
            (by omega : a - b + q < q), hm] at hrem
          simp only [H, hneg, if_true]
          rw [← heq, ← hrem]
          ring
        · rw [Int.emod_eq_of_lt (by omega : 0 ≤ a - b) (by omega : a - b < q)] at hm
          simp only [H, hneg, if_false, add_zero]
          rw [hm, heq]
      obtain ⟨x, y, hx, hy, hxy⟩ := ih hH hH'
      refine ⟨a + q * x, b + q * y, fitsCons hq ha ha' hga hx, fitsCons hq hb hb' hgb hy, ?_⟩
      calc
        (a + q * x) - (b + q * y) = (a - b) + q * (x - y) := by ring
        _ = d := by rw [hxy, hab]

private lemma modEqSum {ι : Type} {q : ℤ} {x y : ι → ℤ} (S : Finset ι)
    (h : ∀ i ∈ S, x i ≡ y i [ZMOD q]) :
    (∑ i ∈ S, x i) ≡ (∑ i ∈ S, y i) [ZMOD q] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma addDigits {q : ℤ} (hq : 0 < q) (j : ℕ)
    (x : Fin 4 → ℤ) {c : ℤ} (hc : 0 ≤ c) (hc' : c ≤ 3) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 3 ∧
      digit q ((∑ i, x i) + c) j = ((∑ i, digit q (x i) j) + k) % q := by
  induction j generalizing x c with
  | zero =>
    refine ⟨c, hc, hc', ?_⟩
    have h : (∑ i, x i) ≡ (∑ i, x i % q) [ZMOD q] :=
      modEqSum Finset.univ (fun i _ => by simp [Int.ModEq])
    exact (h.add_right c : _)
  | succ j ih =>
    let r := (∑ i, x i % q) + c
    have hr : 0 ≤ r := add_nonneg
      (Finset.sum_nonneg fun i _ => Int.emod_nonneg (x i) hq.ne') hc
    have hr' : r < 4 * q := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
        (fun i _ => show x i % q ≤ q - 1 by
          have := Int.emod_lt_of_pos (x i) hq
          omega)
      simp at h
      dsimp [r]
      omega
    have hh : ((∑ i, x i) + c) / q = (∑ i, x i / q) + r / q := by
      rw [show (∑ i, x i) + c = r + q * (∑ i, x i / q) by
        dsimp [r]
        rw [Finset.mul_sum]
        rw [add_right_comm, ← Finset.sum_add_distrib]
        simp only [Int.emod_add_mul_ediv]]
      rw [Int.add_mul_ediv_left _ _ hq.ne', add_comm]
    obtain ⟨k, hk, hk', he⟩ := ih (fun i => x i / q) (Int.ediv_nonneg hr hq.le)
      (show r / q ≤ 3 by have := Int.ediv_lt_of_lt_mul hq hr'; omega)
    refine ⟨k, hk, hk', ?_⟩
    simpa only [digit, hh] using he

private def repeated (q t : ℤ) : ℕ → ℤ → ℤ
  | 0, x => x
  | n + 1, x => t + q * repeated q t n x

private lemma repeatedTail (q t x : ℤ) (n : ℕ) :
    repeated q t n x = repeated q t n 0 + q ^ n * x := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    simp only [repeated, ih, pow_succ]
    ring

private lemma repeatedDigit {q t : ℤ} (hq : 0 < q) (ht : 0 ≤ t) (ht' : t < q)
    (x : ℤ) {n j : ℕ} (hj : j < n) :
    digit q (repeated q t n x) j = t := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    change digit q (t + q * repeated q t n x) j = t
    rcases j with _ | j
    · exact (digitCons hq ht ht').1
    · rw [(digitCons hq ht ht').2]
      exact ih (by omega)

private lemma repeatedBounds {q t : ℤ} (hq : 0 < q) (ht : 0 ≤ t) (ht' : t < q) (n : ℕ) :
    0 ≤ repeated q t n 0 ∧ repeated q t n 0 < q ^ n := by
  induction n with
  | zero => norm_num [repeated]
  | succ n ih => exact consBounds hq ht ht' ih.1 ih.2


private def good (q : ℕ) (f : ℤ → ℤ) (s a : ℤ) : Prop :=
  ∃ d : ℤ, ∃ b : Bool, a ≡ f d + weight b * d - s [ZMOD (q : ℤ)]

private lemma goodZero (q : ℕ) (f : ℤ → ℤ) :
    good q f (f 1 + 1) 0 := by
  refine ⟨1, true, ?_⟩
  simp [weight]

private lemma goodMax (q : ℕ) (f : ℤ → ℤ) :
    good q f (f 1 + 1) ((q : ℤ) - 1) := by
  refine ⟨1, false, Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩⟩
  simp [weight]
  ring

private lemma goodCover (q : ℕ) (hq : 0 < (q : ℤ)) (f : ℤ → ℤ) (s d : ℤ) :
    ∃ a b : ℤ, (0 ≤ a ∧ a < (q : ℤ) ∧ good q f s a) ∧
      (0 ≤ b ∧ b < (q : ℤ) ∧ good q f s b) ∧ a - b ≡ d [ZMOD (q : ℤ)] := by
  let a := f d + d - s
  let b := f d - s
  have ha : a % (q : ℤ) ≡ a [ZMOD (q : ℤ)] := by simp [Int.ModEq]
  have hb : b % (q : ℤ) ≡ b [ZMOD (q : ℤ)] := by simp [Int.ModEq]
  refine ⟨a % (q : ℤ), b % (q : ℤ),
    ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq, d, true, ?_⟩,
    ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq, d, false, ?_⟩, ?_⟩
  · simpa [a, weight] using ha
  · simpa [b, weight] using hb
  · have h := ha.sub hb
    rwa [show a - b = d by simp [a, b]] at h

private lemma goodFour {q : ℕ} {f : ℤ → ℤ} (hf : avoids 4 q f)
    (s : ℤ) (a : Fin 4 → ℤ) (ha : ∀ i, good q f s (a i)) (c : ℤ)
    (hc : 0 ≤ c) (hc' : c ≤ 3) :
    ¬ ((∑ i, a i) + c) ≡ 4 - 4 * s [ZMOD (q : ℤ)] := by
  intro h
  choose x b hx using ha
  let z (i : Fin 4) := f (x i) + weight (b i) * x i
  have hs : (∑ i, a i) ≡ (∑ i, z i) - 4 * s [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ q).1
    push_cast
    have he (i : Fin 4) : (a i : ZMod q) = (z i : ZMod q) - (s : ZMod q) := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ q).2 (hx i)
    simp [he, Finset.sum_sub_distrib, nsmul_eq_mul]
  have ht : ((∑ i, z i) - 4 * s + c) ≡ 4 - 4 * s [ZMOD (q : ℤ)] :=
    (hs.add (Int.ModEq.refl c)).symm.trans h
  apply hf x b (level_le_four q x) (4 - c) (by omega) (by omega)
  have he := ht.add (Int.ModEq.refl (4 * s - c))
  convert he using 1 <;> ring

private lemma twiceResidue {m r x : ℤ} (hr : 0 ≤ r) (hr' : r < m)
    (hx : 0 ≤ x) (hx' : x < 2 * m) (h : x ≡ r [ZMOD m]) :
    x = r ∨ x = r + m := by
  change x % m = r % m at h
  rw [Int.emod_eq_of_lt hr hr'] at h
  by_cases ht : x < m
  · rw [Int.emod_eq_of_lt hx ht] at h
    exact Or.inl h
  · right
    have he : x % m = (x - m) % m := by simp
    rw [he, Int.emod_eq_of_lt (by omega : 0 ≤ x - m) (by omega : x - m < m)] at h
    omega

-- A sum congruent to the target must equal either the target or the target
-- plus the modulus. They have the same five higher digits, so one of those
-- positions lies outside the exceptional positions of all four summands.
private lemma missing {q : ℕ} (hq : 5 ≤ q) {f : ℤ → ℤ} (hf : avoids 4 q f)
    (s : ℤ) :
    ∃ r : ℤ, ∀ x : Fin 4 → ℤ, (∀ i, fits (q : ℤ) (good q f s) 6 (x i)) →
      ¬ (∑ i, x i) ≡ r [ZMOD (2 * (q : ℤ) ^ 6 - 1)] := by
  classical
  have hq5 : 5 ≤ (q : ℤ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℤ) := by omega
  let Q : ℤ := (q : ℤ) ^ 6
  have hQ : 1 ≤ Q := by have : 0 < Q := pow_pos hq0 _; omega
  let t := (4 - 4 * s) % (q : ℤ)
  have ht : 0 ≤ t := Int.emod_nonneg _ hq0.ne'
  have ht' : t < (q : ℤ) := Int.emod_lt_of_pos _ hq0
  let r : ℤ := 1 + (q : ℤ) * repeated (q : ℤ) t 5 0
  have hr := consBounds hq0 (by decide : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < q)
    (repeatedBounds hq0 ht ht' 5).1 (repeatedBounds hq0 ht ht' 5).2
  refine ⟨r, fun x hx he => ?_⟩
  have hlo : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx i).1
  have hhi : (∑ i, x i) ≤ 4 * (Q - 1) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun i _ => show x i ≤ Q - 1 by have hi : x i < Q := (hx i).2.1; omega)
    have hh' : (∑ i, x i) ≤ 4 * Q - 4 := by simpa [nsmul_eq_mul] using hh
    omega
  have hrQ : r < Q := hr.2
  have hr0 : 0 ≤ r := hr.1
  have hx0 := twiceResidue hr0 (by omega) hlo (by omega) he
  choose e he' using fun i => (hx i).2.2
  have hcard : (Finset.univ.image e).card ≤ 4 := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := e)
  have hfive : (Finset.Icc 1 5 : Finset ℕ).card = 5 := by decide
  obtain ⟨j, hj, hje⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.image e) (t := Finset.Icc 1 5) (by omega)
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hj5 := (Finset.mem_Icc.mp hj).2
  have hd (i : Fin 4) : good q f s (digit (q : ℤ) (x i) j) :=
    he' i j (by omega) fun h => hje (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  have htarget : digit (q : ℤ) (∑ i, x i) j = t := by
    have hj' : ∃ k : ℕ, j = k + 1 ∧ k < 5 := ⟨j - 1, by omega, by omega⟩
    obtain ⟨k, rfl, hk⟩ := hj'
    rcases hx0 with hh | hh
    · rw [hh]
      exact ((digitCons hq0 (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < q)).2 k).trans
        (repeatedDigit hq0 ht ht' 0 hk)
    · have hrewrite : r + (2 * Q - 1) = 0 + (q : ℤ) * repeated (q : ℤ) t 5 2 := by
        dsimp [r, Q]
        rw [repeatedTail (q : ℤ) t 2 5]
        ring
      rw [hh, hrewrite, (digitCons hq0 le_rfl hq0).2]
      exact repeatedDigit hq0 ht ht' 2 hk
  obtain ⟨c, hc, hc', hsum⟩ := addDigits hq0 j x (by decide : (0 : ℤ) ≤ 0)
    (by decide : (0 : ℤ) ≤ 3)
  rw [add_zero, htarget] at hsum
  apply goodFour hf s (fun i => digit (q : ℤ) (x i) j) hd c hc hc'
  exact hsum.symm

private lemma intervalExample :
    ∃ (m : ℕ) (U V : Finset ℤ), 1 ≤ m ∧
    (∀ d : ℤ, (∃ u ∈ U, ∃ v ∈ V, d = u - v) ↔ (1 ≤ d ∧ d ≤ m)) ∧
    ∃ r : ℤ, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ v₁ ∈ V, ∀ v₂ ∈ V,
      (u₁ + u₂ + v₁ + v₂) % m ≠ r % m := by
  classical
  obtain ⟨q, hq, f, hf⟩ := modularBasis
  have hq0 : 0 < (q : ℤ) := by exact_mod_cast (show 0 < q by omega)
  let Q := (q : ℤ) ^ 6
  have hQ : 1 ≤ Q := by have : 0 < Q := pow_pos hq0 _; omega
  let s := f 1 + 1
  let m : ℕ := 2 * q ^ 6 - 1
  have hm0 : 1 ≤ 2 * q ^ 6 := by
    have hqpos : 0 < q := by omega
    have : 0 < 2 * q ^ 6 := by positivity
    omega
  have hm : (m : ℤ) = 2 * Q - 1 := by
    simp [m, Q, Nat.cast_sub hm0]
  let A : Finset ℤ := (Finset.Ico 0 Q).filter (fits (q : ℤ) (good q f s) 6)
  have hA (x : ℤ) : x ∈ A ↔ fits (q : ℤ) (good q f s) 6 x := by
    simp only [A, Finset.mem_filter, Finset.mem_Ico, and_iff_right_iff_imp]
    exact fun h => ⟨h.1, h.2.1⟩
  have hrep (d : ℤ) (hd : 1 - Q ≤ d) (hd' : d < Q) :
      ∃ x ∈ A, ∃ y ∈ A, x - y = d := by
    have aux (t : ℤ) (ht : 0 ≤ t) (ht' : t < Q) :=
      exactDigits hq0 (goodZero q f) (goodMax q f) (goodCover q hq0 f s) 6 ht ht'
    by_cases h : 0 ≤ d
    · obtain ⟨x, y, hx, hy, he⟩ := aux d h hd'
      exact ⟨x, (hA x).2 hx, y, (hA y).2 hy, he⟩
    · obtain ⟨x, y, hx, hy, he⟩ := aux (-d) (by omega) (by omega)
      exact ⟨y, (hA y).2 hy, x, (hA x).2 hx, by omega⟩
  let U := A.image fun x => x + Q
  refine ⟨m, U, A, by omega, ?_, ?_⟩
  · intro d
    constructor
    · rintro ⟨u, hu, y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx' := (hA x).1 hx
      have hy' := (hA y).1 hy
      have hxb : x < Q := hx'.2.1
      have hyb : y < Q := hy'.2.1
      have := hx'.1
      have := hy'.1
      omega
    · intro h
      obtain ⟨x, hx, y, hy, he⟩ := hrep (d - Q) (by omega) (by omega)
      exact ⟨x + Q, Finset.mem_image_of_mem _ hx, y, hy, by omega⟩
  · obtain ⟨r, hr⟩ := missing hq hf s
    refine ⟨r + 2 * Q, fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ he => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu₂
    let x : Fin 4 → ℤ := ![a, b, v₁, v₂]
    have hx : ∀ i, fits (q : ℤ) (good q f s) 6 (x i) := by
      intro i
      fin_cases i
      · exact (hA a).1 ha
      · exact (hA b).1 hb
      · exact (hA v₁).1 hv₁
      · exact (hA v₂).1 hv₂
    have he' : (∑ i, x i) + 2 * Q ≡ r + 2 * Q [ZMOD (2 * Q - 1)] := by
      change (a + Q + (b + Q) + v₁ + v₂) ≡ r + 2 * Q [ZMOD (m : ℤ)] at he
      rw [hm] at he
      have hsum : (∑ i, x i) = a + b + v₁ + v₂ := by
        simp [Fin.sum_univ_succ, x, add_assoc]
      convert he using 1
      rw [hsum]
      ring
    exact hr x hx (Int.ModEq.add_right_cancel (Int.ModEq.refl _) he')

end Proof_S_mo_470611

theorem OMA.solution : type_of% @OMA.S_mo_470611.main := by
  exact Proof_S_mo_470611.intervalExample
