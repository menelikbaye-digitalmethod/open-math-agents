import OMAStatements.S_mo_172350
import Mathlib

namespace P172350
open OMA.S_mo_172350

variable {A : Type*} [CommRing A]

def S : List A → Set A
  | [] => {1}
  | x :: xs => {v | ∃ y ∈ S xs, ∃ (m : ℕ) (a : A), v = x ^ m * (y + a * x)}

lemma S_nil (v : A) : v ∈ S ([] : List A) ↔ v = 1 := Iff.rfl

lemma S_cons (x : A) (xs : List A) (v : A) :
    v ∈ S (x :: xs) ↔ ∃ y ∈ S xs, ∃ (m : ℕ) (a : A), v = x ^ m * (y + a * x) := Iff.rfl

lemma S_one (xs : List A) : (1 : A) ∈ S xs := by
  induction xs with
  | nil => exact (S_nil _).mpr rfl
  | cons x xs ih => exact (S_cons _ _ _).mpr ⟨1, ih, 0, 0, by ring⟩

lemma S_mul (xs : List A) {v w : A} (hv : v ∈ S xs) (hw : w ∈ S xs) : v * w ∈ S xs := by
  induction xs generalizing v w with
  | nil =>
    rw [S_nil] at hv hw ⊢
    rw [hv, hw, mul_one]
  | cons x xs ih =>
    obtain ⟨y, hy, m, a, rfl⟩ := (S_cons _ _ _).mp hv
    obtain ⟨y', hy', m', a', rfl⟩ := (S_cons _ _ _).mp hw
    exact (S_cons _ _ _).mpr ⟨y * y', ih hy hy', m + m', a * y' + a' * y + a * a' * x, by ring⟩

def SM (xs : List A) : Submonoid A where
  carrier := S xs
  mul_mem' := fun hv hw => S_mul xs hv hw
  one_mem' := S_one xs

lemma mem_SM (xs : List A) (v : A) : v ∈ SM xs ↔ v ∈ S xs := Iff.rfl

lemma fold_iff (n : ℕ) (x : Fin n → A) (v : A) :
    (∃ (a : Fin n → A) (m : Fin n → ℕ),
      (List.finRange n).foldr (fun i y => x i ^ m i * (y + a i * x i)) 1 = v) ↔
      v ∈ S (List.ofFn x) := by
  induction n generalizing v with
  | zero =>
    simp only [List.finRange_zero, List.foldr_nil, List.ofFn_zero, S_nil, exists_const]
    exact eq_comm
  | succ n ih =>
    rw [List.ofFn_succ, S_cons]
    constructor
    · rintro ⟨a, m, h⟩
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map] at h
      exact ⟨_, (ih (fun i => x i.succ) _).mp ⟨fun i => a i.succ, fun i => m i.succ, rfl⟩,
        m 0, a 0, h.symm⟩
    · rintro ⟨y, hy, m0, a0, rfl⟩
      obtain ⟨a', m', h'⟩ := (ih (fun i => x i.succ) y).mpr hy
      refine ⟨Fin.cons a0 a', Fin.cons m0 m', ?_⟩
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [h']

lemma noZero (n : ℕ) (P : Fin (n + 1) → Ideal A) (hP : ∀ i, (P i).IsPrime) (x : Fin n → A)
    (h : ∀ i : Fin n, x i ∉ P i.castSucc ∧ x i ∈ P i.succ ∧ P i.castSucc ≤ P i.succ) :
    ∀ v ∈ S (List.ofFn x), v ∉ P 0 := by
  induction n with
  | zero =>
    intro v hv hv0
    rw [List.ofFn_zero, S_nil] at hv
    subst hv
    exact (hP 0).ne_top ((Ideal.eq_top_iff_one _).mpr hv0)
  | succ n ih =>
    intro v hv hv0
    rw [List.ofFn_succ, S_cons] at hv
    obtain ⟨y, hy, m, a, rfl⟩ := hv
    have h0 := h 0
    rw [Fin.castSucc_zero] at h0
    have h1 : y + a * x 0 ∈ P 0 :=
      ((hP 0).mem_or_mem hv0).resolve_left (fun hx => h0.1 ((hP 0).mem_of_pow_mem m hx))
    have h2 : y ∈ P (Fin.succ 0) := by
      have h3 := h0.2.2 h1
      have hx := (P (Fin.succ 0)).mul_mem_left a h0.2.1
      simpa using (P (Fin.succ 0)).sub_mem h3 hx
    exact ih (fun i => P i.succ) (fun i => hP _) (fun i => x i.succ)
      (fun i => by
        have h4 := h i.succ
        rw [← Fin.succ_castSucc] at h4
        exact h4) y hy h2

lemma exists_series (n : ℕ) (x : Fin n → A) (I : Ideal A)
    (hI : ∀ v ∈ S (List.ofFn x), v ∉ I) :
    ∃ l : LTSeries (PrimeSpectrum A), l.length = n ∧ I ≤ l.head.asIdeal := by
  induction n generalizing I with
  | zero =>
    have hne : I ≠ ⊤ := fun h => hI 1 (S_one _) (h ▸ Submodule.mem_top)
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
    exact ⟨RelSeries.singleton _ ⟨M, hM.isPrime⟩, rfl, hIM⟩
  | succ n ih =>
    rw [List.ofFn_succ] at hI
    have hd : Disjoint (I : Set A) (SM (x 0 :: List.ofFn fun i => x i.succ) : Set A) := by
      rw [Set.disjoint_left]
      intro v hvI hvS
      exact hI v hvS hvI
    obtain ⟨p, hp, hIp, hpd⟩ := Ideal.exists_le_prime_disjoint I _ hd
    rw [Set.disjoint_left] at hpd
    have hx0 : x 0 ∉ p := fun hx => hpd hx ((S_cons _ _ _).mpr ⟨1, S_one _, 1, 0, by ring⟩)
    obtain ⟨l, hl, hJ⟩ := ih (fun i => x i.succ) (p ⊔ Ideal.span {x 0}) (by
      intro y hy hyJ
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hyJ
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hw
      exact hpd hu ((S_cons _ _ _).mpr ⟨u + r * x 0, hy, 0, -r, by ring⟩))
    have hlt : (⟨p, hp⟩ : PrimeSpectrum A) < l.head := by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      exact SetLike.lt_iff_le_and_exists.mpr ⟨le_sup_left.trans hJ, x 0,
        hJ (Ideal.mem_sup_right (Ideal.subset_span rfl)), hx0⟩
    exact ⟨l.cons ⟨p, hp⟩ hlt, by simp [hl], by simpa using hIp⟩

lemma CL (n : ℕ) : dimensionLT A n ↔ ¬ ((n : WithBot ℕ∞) ≤ ringKrullDim A) := by
  rw [ringKrullDim, Order.le_krullDim_iff]
  unfold dimensionLT
  simp only [fold_iff]
  constructor
  · rintro h ⟨l, rfl⟩
    choose x hx using fun i : Fin l.length =>
      SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (l.step i))
    exact noZero l.length (fun i => (l i).asIdeal) (fun i => (l i).isPrime) x
      (fun i => ⟨(hx i).2, (hx i).1, (l.step i).le⟩) 0 (h x) (zero_mem _)
  · intro h x
    by_contra h0
    obtain ⟨l, hl, -⟩ := exists_series n x ⊥ (by
      intro v hv hv0
      rw [Ideal.mem_bot] at hv0
      subst hv0
      exact h0 hv)
    exact h ⟨l, hl⟩

end P172350

open P172350 in
theorem OMA.solution : type_of% @OMA.S_mo_172350.main := by
  intro R _ _ n
  rw [CL, CL, Polynomial.ringKrullDim_of_isNoetherianRing]
  apply not_congr
  generalize ringKrullDim R = d
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have h1 : (((⊤ : ℕ∞) : WithBot ℕ∞) + 1) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
      rw [h1, WithBot.coe_top]
      simp
    | coe k =>
      norm_cast
      omega
