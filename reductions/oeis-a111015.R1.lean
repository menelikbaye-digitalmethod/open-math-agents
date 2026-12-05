import OMAStatements.S_oeis_a111015

namespace OMA.R_oeis_a111015_R1
open OMA.S_oeis_a111015

/-- For square parameters only two ordinary signed integer powers are needed. -/
def H1 : Prop := ∀ k d : ℕ, 1 ≤ k → 2*k=d^2 → ∀ b : ℕ, ∃ e > b,
  (e.Prime ∨ ∃ j : ℕ, e=2^j) ∧
    (((1+(d:ℤ))^e+(1-(d:ℤ))^e).toNat / 2).Prime

/-- For nonsquare parameters use only prime or dyadic exponents. Trial divisors
need be tested only when the negative of 2k times the norm is a square modulo the divisor. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ IsSquare (2*k) → ∀ b : ℕ, ∃ e > b,
  (e.Prime ∨ ∃ j : ℕ, e=2^j) ∧
  ∀ q : ℕ, q.Prime → q^2 ≤ (frac k (e-1)).1 →
    IsSquare (-(2*(k:ZMod q))*(1-2*(k:ZMod q))^e) → ¬ q ∣ (frac k (e-1)).1

lemma coordinates (k i : ℕ) :
    (⟨1,1⟩ : Zsqrtd (2*(k:ℤ)))^(i+1) = ⟨(frac k i).1,(frac k i).2⟩ := by
  induction i with
  | zero => simp [frac]
  | succ i ih =>
    rw [pow_succ _ (i+1),ih]
    apply Zsqrtd.ext <;> simp [frac,Zsqrtd.re_mul,Zsqrtd.im_mul]

lemma increasing {k : ℕ} (hk : 1 ≤ k) : StrictMono (fun i => (frac k i).1) := by
  have pos (i : ℕ) : 0 < (frac k i).1 ∧ 0 < (frac k i).2 := by
    induction i with
    | zero => simp [frac]
    | succ i ih => simp only [frac]; constructor <;> omega
  apply strictMono_nat_of_lt_succ
  intro i
  have bottom := (pos i).2
  change (frac k i).1 < (frac k i).1+2*k*(frac k i).2
  have : 0 < 2*k*(frac k i).2 := by positivity
  omega

/-- Odd powers preserve divisibility of the real coordinate, including when
the quadratic algebra splits. -/
lemma odd_power {D : ℤ} (z : Zsqrtd D) {e : ℕ} (odd : Odd e) : z.re ∣ (z^e).re := by
  have even_im (n : ℕ) : z.re ∣ (z^(2*n)).im := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨2*(z^(2*n)).re*z.im+v*(z.re*z.re+D*z.im*z.im),?_⟩
      rw [show 2*(n+1)=2*n+2 by omega,pow_add,pow_two]
      simp only [Zsqrtd.im_mul,Zsqrtd.re_mul,hv]
      ring
  obtain ⟨n,rfl⟩ := odd
  obtain ⟨v,hv⟩ := even_im n
  refine ⟨(z^(2*n)).re+D*v*z.im,?_⟩
  rw [pow_succ,Zsqrtd.re_mul,hv]
  ring

lemma prime_exponent {k i : ℕ} (hk : 1 ≤ k) (hp : (frac k i).1.Prime) :
    (i+1).Prime ∨ ∃ j : ℕ, i+1=2^j := by
  rcases (i+1).eq_two_pow_or_exists_odd_prime_and_dvd with dyad | ⟨q,prime,⟨d,hd⟩,odd⟩
  · exact Or.inr dyad
  by_cases one : d=1
  · exact Or.inl (by simpa [hd,one] using prime)
  have d1 : 1 ≤ d := by
    by_contra! h
    simp [show d=0 by omega] at hd
  have dlt : d < i+1 := by
    have := Nat.mul_le_mul_right d prime.two_le
    omega
  let z : Zsqrtd (2*(k:ℤ)) := ⟨1,1⟩
  have divides := odd_power (z^d) odd
  rw [← pow_mul,Nat.mul_comm d q,← hd] at divides
  have coordD : (z^d).re=((frac k (d-1)).1:ℤ) := by
    simpa [Nat.sub_add_cancel d1,z] using congrArg Zsqrtd.re (coordinates k (d-1))
  have coordI := congrArg Zsqrtd.re (coordinates k i)
  rw [coordD] at divides
  change _ ∣ ((⟨1,1⟩ : Zsqrtd (2*(k:ℤ)))^(i+1)).re at divides
  rw [coordI] at divides
  change ((frac k (d-1)).1 : ℤ) ∣ ((frac k i).1 : ℤ) at divides
  have div : (frac k (d-1)).1 ∣ (frac k i).1 := by exact_mod_cast divides
  have lo := increasing hk (show 0 < d-1 by omega)
  have hi := increasing hk (show d-1 < i by omega)
  change 1 < (frac k (d-1)).1 at lo
  exact False.elim ((Nat.prime_def_lt'.mp hp).2 _ lo hi div)

/-- This sparse set of exponents captures all prime numerators. -/
lemma sparse_iff {k : ℕ} (hk : 1 ≤ k) :
    {p : ℕ | p.Prime ∧ ∃ i, (frac k i).1 = p}.Infinite ↔
      ∀ b : ℕ, ∃ e > b, (e.Prime ∨ ∃ j : ℕ, e=2^j) ∧ (frac k (e-1)).1.Prime := by
  constructor
  · intro inf b
    obtain ⟨p,⟨prime,i,rfl⟩,lt⟩ := inf.exists_gt ((frac k b).1)
    have bi := (increasing hk).lt_iff_lt.mp lt
    exact ⟨i+1,by omega,prime_exponent hk prime,by simpa using prime⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨e,lt,_,prime⟩ := h (b+1)
    have le := (increasing hk).id_le (e-1)
    exact ⟨(frac k (e-1)).1,⟨prime,e-1,rfl⟩,by dsimp at le; omega⟩

lemma split_value {k d : ℕ} (hd : 2*k=d^2) (i : ℕ) :
    (((1+(d:ℤ))^(i+1)+(1-(d:ℤ))^(i+1)).toNat)/2 = (frac k i).1 := by
  have hdz : 2*(k:ℤ)=(d:ℤ)^2 := by exact_mod_cast hd
  have pair (j : ℕ) :
      (1+(d:ℤ))^(j+1)=(frac k j).1+(d:ℤ)*(frac k j).2 ∧
      (1-(d:ℤ))^(j+1)=(frac k j).1-(d:ℤ)*(frac k j).2 := by
    induction j with
    | zero => simp [frac]
    | succ j ih =>
      constructor
      · rw [pow_succ,ih.1]
        simp only [frac,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hdz]
        ring
      · rw [pow_succ,ih.2]
        simp only [frac,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hdz]
        ring
  rw [(pair i).1,(pair i).2]
  omega

lemma norm_filter {k i q : ℕ} (div : q ∣ (frac k i).1) :
    IsSquare (-(2*(k:ZMod q))*(1-2*(k:ZMod q))^(i+1)) := by
  let z : Zsqrtd (2*(k:ℤ)) := ⟨1,1⟩
  have norm := (Zsqrtd.normMonoidHom (d:=2*(k:ℤ))).map_pow z (i+1)
  change (z^(i+1)).norm=z.norm^(i+1) at norm
  rw [show z^(i+1)=_ from coordinates k i] at norm
  change ((frac k i).1:ℤ)*(frac k i).1-2*(k:ℤ)*(frac k i).2*(frac k i).2 =
    (1*1-2*(k:ℤ)*1*1)^(i+1) at norm
  have h := congrArg (fun x : ℤ => (x:ZMod q)) norm
  push_cast at h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr div] at h
  simp only [zero_mul,mul_one] at h
  refine ⟨2*(k:ZMod q)*(frac k i).2,?_⟩
  rw [← h]
  ring

lemma necessary (orig : type_of% @OMA.S_oeis_a111015.main) : H1 ∧ H2 := by
  constructor
  · intro k d hk hd b
    obtain ⟨e,lt,rank,prime⟩ := (sparse_iff hk).mp (orig k hk) b
    have eq := split_value hd (e-1)
    rw [Nat.sub_add_cancel (by omega)] at eq
    exact ⟨e,lt,rank,eq ▸ prime⟩
  · intro k hk _ b
    obtain ⟨e,lt,rank,prime⟩ := (sparse_iff hk).mp (orig k hk) b
    refine ⟨e,lt,rank,?_⟩
    intro q hq small _ div
    have qeq := (Nat.prime_dvd_prime_iff_eq hq prime).mp div
    have := hq.two_le
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111015.main := by
  intro split nonsplit k hk
  apply (sparse_iff hk).mpr
  intro b
  by_cases sq : IsSquare (2*k)
  · obtain ⟨d,hd⟩ := sq
    rw [← pow_two] at hd
    obtain ⟨e,lt,rank,prime⟩ := split k d hk hd b
    have eq := split_value hd (e-1)
    rw [Nat.sub_add_cancel (by omega)] at eq
    exact ⟨e,lt,rank,eq ▸ prime⟩
  · obtain ⟨e,lt,rank,test⟩ := nonsplit k hk sq (b+2)
    refine ⟨e,by omega,rank,?_⟩
    let m := (frac k (e-1)).1
    have m1 : 1 < m := increasing hk (show 0 < e-1 by omega)
    by_contra no
    have prime := Nat.minFac_prime (show m ≠ 1 by omega)
    have div := Nat.minFac_dvd m
    have square := norm_filter (k:=k) (i:=e-1) div
    rw [Nat.sub_add_cancel (by omega)] at square
    exact test m.minFac prime (Nat.minFac_sq_le_self (by omega) no) square div

end OMA.R_oeis_a111015_R1
