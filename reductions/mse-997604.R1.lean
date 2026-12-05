import OMAStatements.S_mse_997604

/-!
# Rational-square partial sums of reciprocal squares

A prime p congruent to 2 modulo 5 with 2p ≤ n < 3p detects a nonsquare
after denominators are cleared, by quadratic reciprocity. Forty-nine explicit
primes cover the finite range from 101. The kernel checks the first hundred
indices separately. The only external analytic inputs are the two sides of
the explicit Chebyshev theta bound of Bennett, Martin, O'Bryant and Rechnitzer
(Theorem 1.2, https://arxiv.org/abs/1802.00085), restricted to modulus five.
The complete mathematical proof and certificate are available at
https://github.com/Mapika/open-math-agents/tree/935e2b69c3b7c9069b67019243a383c4534f7d93/research/square-reciprocal-sums .
Source: https://math.stackexchange.com/q/997604 .
-/

namespace ReciprocalSquares
open Finset

/-- A single prime seeing precisely the two multiples p and 2p detects a nonsquare. -/
theorem local_obstruction {n p : ℕ} (hp : p.Prime) (hres : p%5=2) (hlarge : 5<p)
    (hl : 2*p≤n) (hu : n<3*p) :
    ¬ IsSquare (∑ k ∈ Finset.Icc 1 n, (1:ℚ)/(k:ℚ)^2) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let I := Icc 1 n
  let S := (I.erase p).erase (2*p)
  let M := ∏ k ∈ S, k
  have memS {k : ℕ} (hk : k∈S) : 1≤k ∧ k≤n ∧ k≠p ∧ k≠2*p := by
    simpa only [S,I,mem_erase,mem_Icc,and_comm,and_left_comm,and_assoc] using hk
  have Mmod : (M:ZMod p)≠0 := by
    simp only [M,Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have ⟨hk1,hk2,hn1,hn2⟩ := memS hk
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨j,rfl⟩
    have hj : j < 3 := by
      exact (Nat.mul_lt_mul_left hp.pos).mp (by omega : p*j<p*3)
    interval_cases j <;> omega
  have mp : p∈I := mem_Icc.mpr ⟨by omega,by omega⟩
  have mpp : 2*p∈I.erase p := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,hl⟩⟩
  let N := 5*M^2 + ∑ k ∈ S, (2*p*(M/k))^2
  have aux (k : ℕ) (hk : k∈S) : (((2*p*M:ℕ):ℚ)^2)*(1/(k:ℚ)^2) =
      (((2*p*(M/k))^2:ℕ):ℚ) := by
    have hd : k∣M := Finset.dvd_prod_of_mem id hk
    have mul : ((M/k:ℕ):ℚ)*k = (M:ℚ) := by exact_mod_cast Nat.div_mul_cancel hd
    have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (memS hk).1)
    push_cast
    field_simp
    linear_combination ((M:ℚ)+((M/k:ℕ):ℚ)*k)*-mul
  have he : (((2*p*M:ℕ):ℚ)^2)*(∑ k ∈ I, (1:ℚ)/(k:ℚ)^2) = (N:ℚ) := by
    rw [← sum_erase_add _ _ mp,←sum_erase_add _ _ mpp]
    change (((2*p*M:ℕ):ℚ)^2)*((∑ k ∈ S, (1:ℚ)/(k:ℚ)^2)+1/((2*p:ℕ):ℚ)^2+1/(p:ℚ)^2) = _
    rw [mul_add,mul_add,Finset.mul_sum,Finset.sum_congr rfl aux]
    dsimp [N]
    push_cast
    have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring
  intro hs
  obtain ⟨r,hr⟩ := hs
  have ns : IsSquare (N:ℚ) := by
    refine ⟨((2*p*M:ℕ):ℚ)*r,?_⟩
    rw [←he]
    change _* (∑ k ∈ Icc 1 n, (1:ℚ)/(k:ℚ)^2) = _
    rw [hr]; ring
  obtain ⟨v,hv⟩ := Rat.isSquare_natCast_iff.mp ns
  have eqmod : (N:ZMod p) = (v:ZMod p)*(v:ZMod p) := by rw [hv,Nat.cast_mul]
  have he5 : (5:ZMod p)*(M:ZMod p)^2 = (v:ZMod p)^2 := by
    simpa [N,pow_two] using eqmod
  have square5 : IsSquare (5:ZMod p) := by
    refine ⟨(v:ZMod p)/M,?_⟩
    field_simp [Mmod]
    linear_combination he5
  have hp5 : IsSquare (p:ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide)
      (by omega)).mpr (by exact_mod_cast square5)
  have hcast : (p:ZMod 5) = 2 := by
    rw [←ZMod.natCast_mod p 5,hres]; rfl
  rw [hcast] at hp5
  exact (by decide : ¬ IsSquare (2:ZMod 5)) hp5

end ReciprocalSquares


namespace HarmonicCover
open Finset

private noncomputable def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 n).filter (fun p : ℕ => p.Prime ∧ p%5=2), Real.log p

private theorem log_error {x : ℕ} (hx : 8000000000 ≤ x) :
    (x : ℝ)/(160*Real.log x) ≤ x/160 := by
  have hx' : (8000000000:ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

theorem large
    (lower : ∀ x : ℕ, 8000000000 ≤ x →
      (x:ℝ)/4 - x/(160*Real.log x) ≤ theta x)
    (upper : ∀ x : ℕ, 8000000000 ≤ x →
      theta x ≤ (x:ℝ)/4 + x/(160*Real.log x))
    {n : ℕ} (hn : 24000000000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p%5=2 ∧ 5<p ∧ 2*p≤n ∧ n<3*p := by
  let a := n/3
  let b := n/2
  have ha : 8000000000 ≤ a := by dsimp [a]; omega
  have hb : 8000000000 ≤ b := by dsimp [b]; omega
  have hab : a ≤ b := by dsimp [a,b]; omega
  have prop : 41*a < 39*b := by dsimp [a,b]; omega
  have prop' : 41*(a:ℝ) < 39*b := by exact_mod_cast prop
  have strict : theta a < theta b := by
    linarith [lower b hb, upper a ha, log_error hb, log_error ha]
  by_contra missing
  have he : ((Icc 1 a).filter (fun p : ℕ => p.Prime ∧ p%5=2)) =
      ((Icc 1 b).filter (fun p : ℕ => p.Prime ∧ p%5=2)) := by
    ext p
    simp only [mem_filter,mem_Icc]
    constructor
    · exact fun ⟨⟨l,u⟩,h⟩ => ⟨⟨l,u.trans hab⟩,h⟩
    · rintro ⟨⟨l,u⟩,hp,hmod⟩
      by_cases h : p ≤ a
      · exact ⟨⟨l,h⟩,hp,hmod⟩
      exfalso
      apply missing
      dsimp [a,b] at h u
      exact ⟨p,hp,hmod,by omega,by omega,by omega⟩
  exact strict.ne (by unfold theta; rw [he])

end HarmonicCover


namespace HarmonicCover
private def partialSum : ℕ → ℚ
  | 0 => 0
  | n+1 => partialSum n + 1/((n+1:ℕ):ℚ)^2

private theorem partial_eq (n : ℕ) :
    partialSum n = ∑ k ∈ Finset.Icc 1 n, (1:ℚ)/(k:ℚ)^2 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1),←ih]
    rfl

theorem small {n : ℕ} (hl : 1≤n) (hu : n≤100) :
    IsSquare (∑ k ∈ Finset.Icc 1 n, (1:ℚ)/(k:ℚ)^2) ↔ n=1 ∨ n=3 := by
  rw [←partial_eq,Rat.isSquare_iff]
  have table : ∀ i : Fin 101, 0 < i.val →
      ((IsSquare (partialSum i.val).num ∧ IsSquare (partialSum i.val).den) ↔
        i.val=1 ∨ i.val=3) := by
    set_option maxRecDepth 16000 in
      decide +kernel
  exact table ⟨n,by omega⟩ hl

set_option maxRecDepth 100000 in
theorem medium {n : ℕ} (lo : 101 ≤ n) (hi : n < 24000000000) :
    ∃ p : ℕ, p.Prime ∧ p%5=2 ∧ 5<p ∧ 2*p≤n ∧ n<3*p := by
  by_cases h0 : n < 141
  · exact ⟨47, by norm_num, by decide, by decide, by omega, h0⟩
  by_cases h1 : n < 201
  · exact ⟨67, by norm_num, by decide, by decide, by omega, h1⟩
  by_cases h2 : n < 291
  · exact ⟨97, by norm_num, by decide, by decide, by omega, h2⟩
  by_cases h3 : n < 411
  · exact ⟨137, by norm_num, by decide, by decide, by omega, h3⟩
  by_cases h4 : n < 591
  · exact ⟨197, by norm_num, by decide, by decide, by omega, h4⟩
  by_cases h5 : n < 831
  · exact ⟨277, by norm_num, by decide, by decide, by omega, h5⟩
  by_cases h6 : n < 1191
  · exact ⟨397, by norm_num, by decide, by decide, by omega, h6⟩
  by_cases h7 : n < 1761
  · exact ⟨587, by norm_num, by decide, by decide, by omega, h7⟩
  by_cases h8 : n < 2631
  · exact ⟨877, by norm_num, by decide, by decide, by omega, h8⟩
  by_cases h9 : n < 3921
  · exact ⟨1307, by norm_num, by decide, by decide, by omega, h9⟩
  by_cases h10 : n < 5721
  · exact ⟨1907, by norm_num, by decide, by decide, by omega, h10⟩
  by_cases h11 : n < 8571
  · exact ⟨2857, by norm_num, by decide, by decide, by omega, h11⟩
  by_cases h12 : n < 12651
  · exact ⟨4217, by norm_num, by decide, by decide, by omega, h12⟩
  by_cases h13 : n < 18951
  · exact ⟨6317, by norm_num, by decide, by decide, by omega, h13⟩
  by_cases h14 : n < 28401
  · exact ⟨9467, by norm_num, by decide, by decide, by omega, h14⟩
  by_cases h15 : n < 42591
  · exact ⟨14197, by norm_num, by decide, by decide, by omega, h15⟩
  by_cases h16 : n < 63831
  · exact ⟨21277, by norm_num, by decide, by decide, by omega, h16⟩
  by_cases h17 : n < 95721
  · exact ⟨31907, by norm_num, by decide, by decide, by omega, h17⟩
  by_cases h18 : n < 143571
  · exact ⟨47857, by norm_num, by decide, by decide, by omega, h18⟩
  by_cases h19 : n < 215331
  · exact ⟨71777, by norm_num, by decide, by decide, by omega, h19⟩
  by_cases h20 : n < 322941
  · exact ⟨107647, by norm_num, by decide, by decide, by omega, h20⟩
  by_cases h21 : n < 484221
  · exact ⟨161407, by norm_num, by decide, by decide, by omega, h21⟩
  by_cases h22 : n < 726171
  · exact ⟨242057, by norm_num, by decide, by decide, by omega, h22⟩
  by_cases h23 : n < 1089201
  · exact ⟨363067, by norm_num, by decide, by decide, by omega, h23⟩
  by_cases h24 : n < 1633551
  · exact ⟨544517, by norm_num, by decide, by decide, by omega, h24⟩
  by_cases h25 : n < 2450001
  · exact ⟨816667, by norm_num, by decide, by decide, by omega, h25⟩
  by_cases h26 : n < 3674901
  · exact ⟨1224967, by norm_num, by decide, by decide, by omega, h26⟩
  by_cases h27 : n < 5512281
  · exact ⟨1837427, by norm_num, by decide, by decide, by omega, h27⟩
  by_cases h28 : n < 8268321
  · exact ⟨2756107, by norm_num, by decide, by decide, by omega, h28⟩
  by_cases h29 : n < 12402321
  · exact ⟨4134107, by norm_num, by decide, by decide, by omega, h29⟩
  by_cases h30 : n < 18603201
  · exact ⟨6201067, by norm_num, by decide, by decide, by omega, h30⟩
  by_cases h31 : n < 27904731
  · exact ⟨9301577, by norm_num, by decide, by decide, by omega, h31⟩
  by_cases h32 : n < 41857071
  · exact ⟨13952357, by norm_num, by decide, by decide, by omega, h32⟩
  by_cases h33 : n < 62785581
  · exact ⟨20928527, by norm_num, by decide, by decide, by omega, h33⟩
  by_cases h34 : n < 94178001
  · exact ⟨31392667, by norm_num, by decide, by decide, by omega, h34⟩
  by_cases h35 : n < 141266841
  · exact ⟨47088947, by norm_num, by decide, by decide, by omega, h35⟩
  by_cases h36 : n < 211900191
  · exact ⟨70633397, by norm_num, by decide, by decide, by omega, h36⟩
  by_cases h37 : n < 317850261
  · exact ⟨105950087, by norm_num, by decide, by decide, by omega, h37⟩
  by_cases h38 : n < 476775141
  · exact ⟨158925047, by norm_num, by decide, by decide, by omega, h38⟩
  by_cases h39 : n < 715162521
  · exact ⟨238387507, by norm_num, by decide, by decide, by omega, h39⟩
  by_cases h40 : n < 1072743501
  · exact ⟨357581167, by norm_num, by decide, by decide, by omega, h40⟩
  by_cases h41 : n < 1609115241
  · exact ⟨536371747, by norm_num, by decide, by decide, by omega, h41⟩
  by_cases h42 : n < 2413672671
  · exact ⟨804557557, by norm_num, by decide, by decide, by omega, h42⟩
  by_cases h43 : n < 3620508951
  · exact ⟨1206836317, by norm_num, by decide, by decide, by omega, h43⟩
  by_cases h44 : n < 5430762681
  · exact ⟨1810254227, by norm_num, by decide, by decide, by omega, h44⟩
  by_cases h45 : n < 8146143501
  · exact ⟨2715381167, by norm_num, by decide, by decide, by omega, h45⟩
  by_cases h46 : n < 12219214911
  · exact ⟨4073071637, by norm_num, by decide, by decide, by omega, h46⟩
  by_cases h47 : n < 18328822341
  · exact ⟨6109607447, by norm_num, by decide, by decide, by omega, h47⟩
  exact ⟨9164411117, by norm_num, by decide, by decide, by omega, by omega⟩

end HarmonicCover

namespace OMA.R_mse_997604_R1

/-- The published lower Chebyshev bound at modulus five and residue two. -/
def H1 : Prop := ∀ x : ℕ, 8000000000 ≤ x →
  (x:ℝ)/4 - x/(160*Real.log x) ≤ (∑ p ∈ (Finset.Icc 1 x).filter (fun p : ℕ => p.Prime ∧ p%5=2), Real.log p)

/-- The corresponding published upper Chebyshev bound. -/
def H2 : Prop := ∀ x : ℕ, 8000000000 ≤ x →
  (∑ p ∈ (Finset.Icc 1 x).filter (fun p : ℕ => p.Prime ∧ p%5=2), Real.log p) ≤ (x:ℝ)/4 + x/(160*Real.log x)

theorem main : H1 → H2 → type_of% @OMA.S_mse_997604.main := by
  intro lower upper
  ext n
  change (1≤n ∧ IsSquare (∑ k ∈ Finset.Icc 1 n, (1:ℚ)/(k:ℚ)^2)) ↔ n=1 ∨ n=3
  by_cases hl : 1≤n
  · simp only [hl,true_and]
    by_cases hs : n≤100
    · exact HarmonicCover.small hl hs
    have witness : ∃ p : ℕ, p.Prime ∧ p%5=2 ∧ 5<p ∧ 2*p≤n ∧ n<3*p := by
      by_cases hcut : n < 24000000000
      · exact HarmonicCover.medium (by omega) hcut
      · exact HarmonicCover.large lower upper (by omega)
    obtain ⟨p, hp, hres, hlarge, hlow, hup⟩ := witness
    exact iff_of_false (ReciprocalSquares.local_obstruction hp hres hlarge hlow hup) (by omega)
  · simp [hl,(show n≠1 by omega),(show n≠3 by omega)]

end OMA.R_mse_997604_R1
