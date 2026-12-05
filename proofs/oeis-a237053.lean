import OMAStatements.S_oeis_a237053

/-!
# Every run length except two repeats infinitely often in A237053

Franklin T. Adams-Watters posed the conjecture. The proof isolates one new
linear form among the finitely many earlier subset sums, then applies
Dirichlet's theorem on primes in an arithmetic progression.
Lean formalization by Codex.
-/

namespace Quiet237053

/-- Dirichlet's theorem in the parameter of a linear form. -/
theorem primeAlong (a b k : ℕ) (ha : 0 < a) (hab : a.Coprime b) :
    ∃ j : ℕ, k < j ∧ (a*j+b).Prime := by
  obtain ⟨p, hlarge, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (a*k+b) ha.ne' hab.symm
  have hb : b ≤ p := by omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hb).mp hmod.symm
  have heq : p = a*j+b := by omega
  refine ⟨j, ?_, heq ▸ hprime⟩
  by_contra! h
  have := Nat.mul_le_mul_left a h
  omega

/-- Distinct proportional linear forms cannot simultaneously take large prime values
when the prime value of the first form exceeds its leading coefficient. -/
theorem proportional_not_prime {A B c d n : ℕ} (hA : 0 < A)
    (hne : (A,B) ≠ (c,d)) (hdet : A*d = c*B)
    (hp : (A*n+B).Prime) (hlarge : A < A*n+B) : ¬ (c*n+d).Prime := by
  intro hq
  have hid : A*(c*n+d) = c*(A*n+B) := by
    calc
      _ = c*(A*n) + A*d := by ring
      _ = _ := by rw [hdet]; ring
  have hdvd : A*n+B ∣ A*(c*n+d) := by
    rw [hid]
    exact dvd_mul_left _ _
  have hdiv : A*n+B ∣ c*n+d :=
    (hp.dvd_mul.mp hdvd).resolve_left (Nat.not_dvd_of_pos_of_lt hA hlarge)
  have heq : A*n+B = c*n+d :=
    (hq.eq_one_or_self_of_dvd _ hdiv).resolve_left hp.ne_one
  rw [← heq] at hid
  have hAc : A = c := Nat.eq_of_mul_eq_mul_right hp.pos hid
  subst c
  apply hne
  congr 1
  omega

end Quiet237053

namespace Quiet237053

/-- Force one form to vanish modulo a new prime without making the target vanish. -/
private theorem separateForms {A B c b M r : ℕ} (hA : 0 < A) (hc : 0 < c) (hM : 0 < M)
    (hne : A * b ≠ c * B) :
    ∃ p x : ℕ, p.Prime ∧ p ∣ c * (M * x + r) + b ∧ ¬p ∣ A * (M * x + r) + B := by
  obtain ⟨p, hbig, pp⟩ := Nat.exists_infinite_primes (A * (c * M) + A * b + c * B + 1)
  let _ : Fact p.Prime := ⟨pp⟩
  have hden : (c : ZMod p) * M ≠ 0 := by
    intro heq
    have hdvd := (ZMod.natCast_eq_zero_iff (c * M) p).mp (by simpa using heq)
    have hle := Nat.le_mul_of_pos_left (c * M) hA
    exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hc hM) (by omega) hdvd
  let z : ZMod p := -((c : ZMod p) * r + b) / ((c : ZMod p) * M)
  have hz : (c : ZMod p) * ((M : ZMod p) * z + r) + b = 0 := calc
    _ = z * ((c : ZMod p) * M) + ((c : ZMod p) * r + b) := by ring
    _ = 0 := by rw [show z * ((c : ZMod p) * M) = -((c : ZMod p) * r + b) from
                    div_mul_cancel₀ _ hden, neg_add_cancel]
  refine ⟨p, z.val, pp, ?_, ?_⟩
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] using hz
  · intro hdiv
    have hgood := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] at hgood
    have heq : ((A * b : ℕ) : ZMod p) = ((c * B : ℕ) : ZMod p) := by
      push_cast
      linear_combination (A : ZMod p) * hz - (c : ZMod p) * hgood
    apply hne
    simpa only [Nat.mod_eq_of_lt (show A * b < p by omega),
      Nat.mod_eq_of_lt (show c * B < p by omega)] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq

/-- Successively refine a progression, reserving a prime divisor for each excluded form. -/
theorem blockForms (A B : ℕ) (hA : 0 < A) (hab : A.Coprime B) (F : Finset (ℕ × ℕ))
    (hp : ∀ t ∈ F, 0 < t.1) (hne : ∀ t ∈ F, A * t.2 ≠ t.1 * B) :
    ∃ M r L : ℕ, 0 < M ∧ (A * M).Coprime (A * r + B) ∧
      ∀ t ∈ F, ∀ j : ℕ, L ≤ j → ¬(t.1 * (M * j + r) + t.2).Prime := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, 0, 0, by decide, by simpa using hab, by simp⟩
  | @insert t F _ ih =>
    obtain ⟨M, r, L, hM, hc, hblock⟩ := ih
      (fun u hu => hp u (Finset.mem_insert_of_mem hu))
      (fun u hu => hne u (Finset.mem_insert_of_mem hu))
    have ht : 0 < t.1 := hp t (Finset.mem_insert_self t F)
    obtain ⟨p, x, pp, hbad, hgood⟩ := separateForms (r := r) hA ht hM
      (hne t (Finset.mem_insert_self t F))
    refine ⟨M * p, M * x + r, max L (p + 1), Nat.mul_pos hM pp.pos, ?_, ?_⟩
    · rw [← Nat.mul_assoc, Nat.coprime_mul_iff_left]
      refine ⟨?_, pp.coprime_iff_not_dvd.mpr hgood⟩
      rw [show A * (M * x + r) + B = (A * r + B) + (A * M) * x by ring]
      exact (Nat.coprime_add_mul_left_right _ _ _).mpr hc
    · intro u hu j hj
      rcases Finset.mem_insert.mp hu with hut | hu
      · subst u
        intro hprime
        have hdiv : p ∣ t.1 * (M * p * j + (M * x + r)) + t.2 := by
          rw [show t.1 * (M * p * j + (M * x + r)) + t.2 = p * (t.1 * M * j) + (t.1 * (M * x + r) + t.2) by ring]
          exact dvd_add (Nat.dvd_mul_right _ _) hbad
        have heq := (Nat.prime_dvd_prime_iff_eq pp hprime).mp hdiv
        have hjp : p < j := by omega
        have h1 := Nat.le_mul_of_pos_left j (Nat.mul_pos hM pp.pos)
        have h2 := Nat.le_mul_of_pos_left (M * p * j + (M * x + r)) ht
        omega
      · rw [show M * p * j + (M * x + r) = M * (p * j + x) + r by ring]
        apply hblock u hu
        have := Nat.le_mul_of_pos_left j pp.pos
        omega

end Quiet237053

namespace Quiet237053

open OMA.S_oeis_a237053

/-- The possible coefficients of the prime candidate for a run of length `k`. -/
def forms (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 k).powerset.image fun s => (s.card + 1, ∑ i ∈ s, i)

private theorem mem_forms {k : ℕ} {t : ℕ × ℕ} :
    t ∈ forms k ↔ ∃ s ⊆ Finset.Icc 1 k, (s.card + 1, ∑ i ∈ s, i) = t := by
  simp only [forms, Finset.mem_image, Finset.mem_powerset]

theorem forms_pos {k : ℕ} {t : ℕ × ℕ} (h : t ∈ forms k) : 0 < t.1 := by
  obtain ⟨s, _, rfl⟩ := mem_forms.mp h
  exact Nat.succ_pos _

theorem forms_mono {j k : ℕ} (hjk : j ≤ k) : forms j ⊆ forms k := by
  intro t ht
  obtain ⟨s, hs, heq⟩ := mem_forms.mp ht
  refine mem_forms.mpr ⟨s, ?_, heq⟩
  intro i hi
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hs hi)
  exact Finset.mem_Icc.mpr ⟨h1, h2.trans hjk⟩

private theorem translated_sum (n : ℕ) (s : Finset ℕ) :
    (∑ m ∈ s.image (n + ·), m) = s.card * n + ∑ i ∈ s, i := by
  rw [Finset.sum_image (fun _ _ _ _ heq => Nat.add_left_cancel heq)]
  change (∑ i ∈ s, (n + i)) = _
  calc
    _ = (∑ _i ∈ s, n) + (∑ i ∈ s, i) :=
      Finset.sum_add_distrib (s := s) (f := fun _ => n) (g := fun i => i)
    _ = _ := congrArg (· + (∑ i ∈ s, i))
      (Finset.sum_const_nat (s := s) (m := n) (f := fun _ => n) (fun _ _ => rfl))

theorem admissible_iff (n k : ℕ) :
    Admissible n k ↔ ∃ t ∈ forms k, (t.1 * n + t.2).Prime := by
  constructor
  · rintro ⟨s, hs, hp⟩
    let u := s.image (· - n)
    have hu : u ⊆ Finset.Icc 1 k := by
      intro i hi
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hs hm)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have recover : u.image (n + ·) = s := by
      ext m
      simp only [u, Finset.mem_image]
      constructor
      · rintro ⟨i, ⟨e, he, rfl⟩, rfl⟩
        have h1 := (Finset.mem_Icc.mp (hs he)).1
        rwa [show n + (e - n) = e by omega]
      · intro hm
        have h1 := (Finset.mem_Icc.mp (hs hm)).1
        exact ⟨m - n, ⟨m, hm, rfl⟩, by omega⟩
    refine ⟨(u.card + 1, ∑ i ∈ u, i), mem_forms.mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [← recover, translated_sum] at hp
    change ((u.card + 1) * n + ∑ i ∈ u, i).Prime
    rwa [show (u.card + 1) * n + (∑ i ∈ u, i) =
      n + (u.card * n + ∑ i ∈ u, i) by ring]
  · rintro ⟨t, ht, hp⟩
    obtain ⟨s, hs, rfl⟩ := mem_forms.mp ht
    refine ⟨s.image (n + ·), ?_, ?_⟩
    · intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hs hi)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [translated_sum, show n + (s.card * n + ∑ i ∈ s, i) =
          (s.card + 1) * n + ∑ i ∈ s, i by ring]
      exact hp

private theorem fresh_pair {v u : ℕ} (hu : 0 < u) (hlt : u < v)
    (habove : 2 * v - 3 < v + u) :
    (3, v + u) ∈ forms v ∧ (3, v + u) ∉ forms (v - 1) := by
  have hne : v ≠ u := by omega
  constructor
  · refine mem_forms.mpr ⟨{v,u}, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simp [hne]
  · intro h
    obtain ⟨s, hs, heq⟩ := mem_forms.mp h
    have hcount : s.card + 1 = 3 := congrArg Prod.fst heq
    have hsum : (∑ i ∈ s, i) = v + u := congrArg Prod.snd heq
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
    have hx := (Finset.mem_Icc.mp (hs (show x ∈ ({x,y} : Finset ℕ) by simp))).2
    have hy := (Finset.mem_Icc.mp (hs (show y ∈ ({x,y} : Finset ℕ) by simp))).2
    simp [hxy] at hsum
    omega

theorem new_form (v : ℕ) (hv : 3 ≤ v) :
    ∃ A B : ℕ, 0 < A ∧ A.Coprime B ∧ (A,B) ∈ forms v ∧ (A,B) ∉ forms (v - 1) := by
  have p : Nat.Prime 3 := by decide
  by_cases h : 3 ∣ v + (v - 1)
  · refine ⟨3, v + (v - 2), by decide, p.coprime_iff_not_dvd.mpr ?_,
      fresh_pair (by omega) (by omega) (by omega)⟩
    omega
  · exact ⟨3, v + (v - 1), by decide, p.coprime_iff_not_dvd.mpr h,
      fresh_pair (by omega) (by omega) (by omega)⟩

end Quiet237053

namespace Quiet237053

open OMA.S_oeis_a237053

/-- Isolate one primitive prime candidate among finitely many distinct linear forms. -/
private theorem isolatePrime (A B : ℕ) (hA : 0 < A) (hab : A.Coprime B)
    (F : Finset (ℕ × ℕ)) (hpos : ∀ t ∈ F, 0 < t.1) (hnew : (A,B) ∉ F) (N : ℕ) :
    ∃ n > N, (A*n+B).Prime ∧ ∀ t ∈ F, ¬(t.1*n+t.2).Prime := by
  classical
  let F' := F.filter fun t => A*t.2 ≠ t.1*B
  obtain ⟨M,r,L,hM,hcop,hblock⟩ := blockForms A B hA hab F'
    (fun t ht => hpos t (Finset.mem_filter.mp ht).1) (fun _ ht => (Finset.mem_filter.mp ht).2)
  obtain ⟨j,hj,hp⟩ := primeAlong (A*M) (A*r+B) (L+N+A+1) (Nat.mul_pos hA hM) hcop
  let n := M*j+r
  have hjn : j ≤ n := by
    dsimp [n]
    calc
      j = 1*j := (one_mul j).symm
      _ ≤ M*j := Nat.mul_le_mul_right _ hM
      _ ≤ M*j+r := Nat.le_add_right _ _
  have hpn : (A*n+B).Prime := by
    simpa only [n, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hp
  have hnval : n ≤ A*n+B := by
    calc
      n = 1*n := (one_mul n).symm
      _ ≤ A*n := Nat.mul_le_mul_right _ hA
      _ ≤ A*n+B := Nat.le_add_right _ _
  refine ⟨n, by omega, hpn, ?_⟩
  intro t ht
  by_cases hd : A*t.2 = t.1*B
  · apply proportional_not_prime hA _ hd hpn (by omega)
    intro he
    apply hnew
    rw [he]
    exact ht
  · exact hblock t (Finset.mem_filter.mpr ⟨ht,hd⟩) j (by omega)

private theorem least_run {n v : ℕ} (hv : Admissible n v)
    (hprev : ∀ k < v, ¬Admissible n k) : a n = v := by
  apply le_antisymm
  · exact csInf_le' (s := {k : ℕ | Admissible n k}) hv
  · apply le_csInf (s := {k : ℕ | Admissible n k}) ⟨v,hv⟩
    intro k hk
    by_contra! h
    exact hprev k h hk

private theorem infinite_of_new {v : ℕ}
    (hnew : ∃ A B : ℕ, 0 < A ∧ A.Coprime B ∧ (A,B) ∈ forms v ∧ (A,B) ∉ forms (v-1)) :
    {n : ℕ | a n = v}.Infinite := by
  obtain ⟨A,B,hA,hab,hv,hprev⟩ := hnew
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n,hn,hp,hblock⟩ := isolatePrime A B hA hab (forms (v-1))
    (fun _ ht => forms_pos ht) hprev N
  refine ⟨n, least_run ((admissible_iff n v).mpr ⟨(A,B),hv,hp⟩) ?_, hn⟩
  intro k hk hbad
  obtain ⟨t,ht,hprime⟩ := (admissible_iff n k).mp hbad
  exact hblock t (forms_mono (show k ≤ v-1 by omega) ht) hprime

theorem all_values (v : ℕ) (hv : v ≠ 2) : {n : ℕ | a n = v}.Infinite := by
  rcases Nat.lt_or_ge v 3 with hsmall | hbig
  · interval_cases v
    · apply Set.infinite_of_forall_exists_gt
      intro N
      obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (N+1)
      refine ⟨p, least_run (v := 0) ?_ (by omega), by omega⟩
      refine ⟨∅, Finset.empty_subset _, ?_⟩
      simpa using hprime
    · apply infinite_of_new
      exact ⟨2,1,by decide,by decide,by decide,by decide⟩
    · exact (hv rfl).elim
  · exact infinite_of_new (new_form v hbig)

end Quiet237053

theorem OMA.solution : type_of% @OMA.S_oeis_a237053.main := Quiet237053.all_values
