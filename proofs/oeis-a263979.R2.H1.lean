import OMAReductions.R_oeis_a263979_R2

/-! Seventeen adjacent ranges certify the finite part of Sondow’s A263979 bound.
Each uses one fixed pair of coordinates and an explicit prime certificate. -/
-- Credit: @studer

namespace A263979FourierFinite

private theorem binary_power {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A Lucas witness, complete prime-power factorization of p−1 and modular
order checks imply primality. The modular powers use repeated squaring. -/
private theorem pratt (p w : ℕ) (f : List ({q : ℕ // q.Prime} × ℕ))
    (factorization : (f.map (fun x => (x.1 : ℕ) ^ x.2)).prod = p - 1)
    (check : npowBinRec (p - 1) (w : ZMod p) = 1 ∧
      f.all (fun x => decide (npowBinRec ((p-1)/(x.1:ℕ)) (w : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (w:ZMod p)
  · rw [← binary_power]
    exact check.1
  · intro q hq hd
    rw [← factorization] at hd
    obtain ⟨b,hb,hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨⟨⟨r,hr⟩,e⟩,hme,rfl⟩ := List.mem_map.mp hb
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hdiv)
    subst q
    rw [← binary_power]
    exact of_decide_eq_true ((List.all_eq_true.mp check.2) _ hme)

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime113 : Nat.Prime 113 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime317 : Nat.Prime 317 := by norm_num
private theorem prime349 : Nat.Prime 349 := by norm_num
private theorem prime359 : Nat.Prime 359 := by norm_num
private theorem prime397 : Nat.Prime 397 := by norm_num
private theorem prime409 : Nat.Prime 409 := by norm_num
private theorem prime421 : Nat.Prime 421 := by norm_num
private theorem prime829 : Nat.Prime 829 := by norm_num
private theorem prime1583 : Nat.Prime 1583 :=
  pratt 1583 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime113⟩,1)] (by decide) (by decide)
private theorem prime1637 : Nat.Prime 1637 :=
  pratt 1637 2 [(⟨_,prime2⟩,2), (⟨_,prime409⟩,1)] (by decide) (by decide)
private theorem prime3491 : Nat.Prime 3491 :=
  pratt 3491 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime349⟩,1)] (by decide) (by decide)
private theorem prime5101 : Nat.Prime 5101 :=
  pratt 5101 6 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime17⟩,1)] (by decide) (by decide)
private theorem prime6983 : Nat.Prime 6983 :=
  pratt 6983 5 [(⟨_,prime2⟩,1), (⟨_,prime3491⟩,1)] (by decide) (by decide)
private theorem prime13967 : Nat.Prime 13967 :=
  pratt 13967 5 [(⟨_,prime2⟩,1), (⟨_,prime6983⟩,1)] (by decide) (by decide)
private theorem prime20201 : Nat.Prime 20201 :=
  pratt 20201 6 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,2), (⟨_,prime101⟩,1)] (by decide) (by decide)
private theorem prime41413 : Nat.Prime 41413 :=
  pratt 41413 6 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime17⟩,1), (⟨_,prime29⟩,1)] (by decide) (by decide)
private theorem prime43451 : Nat.Prime 43451 :=
  pratt 43451 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,2), (⟨_,prime11⟩,1), (⟨_,prime79⟩,1)] (by decide) (by decide)
private theorem prime79601 : Nat.Prime 79601 :=
  pratt 79601 3 [(⟨_,prime2⟩,4), (⟨_,prime5⟩,2), (⟨_,prime199⟩,1)] (by decide) (by decide)
private theorem prime165653 : Nat.Prime 165653 :=
  pratt 165653 2 [(⟨_,prime2⟩,2), (⟨_,prime41413⟩,1)] (by decide) (by decide)
private theorem prime317609 : Nat.Prime 317609 :=
  pratt 317609 3 [(⟨_,prime2⟩,3), (⟨_,prime29⟩,1), (⟨_,prime37⟩,2)] (by decide) (by decide)
private theorem prime1112519 : Nat.Prime 1112519 :=
  pratt 1112519 7 [(⟨_,prime2⟩,1), (⟨_,prime11⟩,1), (⟨_,prime61⟩,1), (⟨_,prime829⟩,1)] (by decide) (by decide)
private theorem prime1262461 : Nat.Prime 1262461 :=
  pratt 1262461 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime53⟩,1), (⟨_,prime397⟩,1)] (by decide) (by decide)
private theorem prime2225039 : Nat.Prime 2225039 :=
  pratt 2225039 11 [(⟨_,prime2⟩,1), (⟨_,prime1112519⟩,1)] (by decide) (by decide)
private theorem prime5040317 : Nat.Prime 5040317 :=
  pratt 5040317 2 [(⟨_,prime2⟩,2), (⟨_,prime29⟩,1), (⟨_,prime43451⟩,1)] (by decide) (by decide)
private theorem prime13363687 : Nat.Prime 13363687 :=
  pratt 13363687 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime7⟩,1), (⟨_,prime67⟩,1), (⟨_,prime1583⟩,1)] (by decide) (by decide)
private theorem prime20104141 : Nat.Prime 20104141 :=
  pratt 20104141 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime151⟩,1), (⟨_,prime317⟩,1)] (by decide) (by decide)
private theorem prime26700469 : Nat.Prime 26700469 :=
  pratt 26700469 6 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime2225039⟩,1)] (by decide) (by decide)
private theorem prime80226449 : Nat.Prime 80226449 :=
  pratt 80226449 3 [(⟨_,prime2⟩,4), (⟨_,prime359⟩,1), (⟨_,prime13967⟩,1)] (by decide) (by decide)
private theorem prime320728489 : Nat.Prime 320728489 :=
  pratt 320728489 17 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime13363687⟩,1)] (by decide) (by decide)
private theorem prime1282154221 : Nat.Prime 1282154221 :=
  pratt 1282154221 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime43⟩,1), (⟨_,prime165653⟩,1)] (by decide) (by decide)
private theorem prime5126490049 : Nat.Prime 5126490049 :=
  pratt 5126490049 11 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime26700469⟩,1)] (by decide) (by decide)

private def Covers (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n ≤ b →
  ∃ x y : ℕ, n < x ∧ n < y ∧ Nat.Prime (x^2+y^2) ∧ x^2+y^2 ≤ 2*(2*n+1)^2

private theorem block (a b x y : ℕ) (hx : b < x) (hy : b < y)
    (hp : Nat.Prime (x^2+y^2)) (hb : x^2+y^2 ≤ 2*(2*a+1)^2) : Covers a b := by
  intro n hna hnb
  refine ⟨x,y,lt_of_le_of_lt hnb hx,lt_of_le_of_lt hnb hy,hp,?_⟩
  exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem append {a b c : ℕ} (first : Covers a b) (second : Covers (b+1) c) :
    Covers a c := by
  intro n hn hn'
  by_cases h : n ≤ b
  · exact first n hn h
  · exact second n (by omega) hn'

private theorem block0 : Covers 0 0 :=
  block 0 0 1 1 (by decide) (by decide) prime2 (by decide)
private theorem block1 : Covers 1 1 :=
  block 1 1 2 3 (by decide) (by decide) prime13 (by decide)
private theorem block2 : Covers 2 3 :=
  block 2 3 4 5 (by decide) (by decide) prime41 (by decide)
private theorem block3 : Covers 4 6 :=
  block 4 6 7 8 (by decide) (by decide) prime113 (by decide)
private theorem block4 : Covers 7 13 :=
  block 7 13 14 15 (by decide) (by decide) prime421 (by decide)
private theorem block5 : Covers 14 25 :=
  block 14 25 26 31 (by decide) (by decide) prime1637 (by decide)
private theorem block6 : Covers 26 49 :=
  block 26 49 50 51 (by decide) (by decide) prime5101 (by decide)
private theorem block7 : Covers 50 99 :=
  block 50 99 100 101 (by decide) (by decide) prime20201 (by decide)
private theorem block8 : Covers 100 198 :=
  block 100 198 199 200 (by decide) (by decide) prime79601 (by decide)
private theorem block9 : Covers 199 396 :=
  block 199 396 397 400 (by decide) (by decide) prime317609 (by decide)
private theorem block10 : Covers 397 793 :=
  block 397 793 794 795 (by decide) (by decide) prime1262461 (by decide)
private theorem block11 : Covers 794 1585 :=
  block 794 1585 1586 1589 (by decide) (by decide) prime5040317 (by decide)
private theorem block12 : Covers 1586 3169 :=
  block 1586 3169 3170 3171 (by decide) (by decide) prime20104141 (by decide)
private theorem block13 : Covers 3170 6331 :=
  block 3170 6331 6332 6335 (by decide) (by decide) prime80226449 (by decide)
private theorem block14 : Covers 6332 12659 :=
  block 6332 12659 12660 12667 (by decide) (by decide) prime320728489 (by decide)
private theorem block15 : Covers 12660 25313 :=
  block 12660 25313 25314 25325 (by decide) (by decide) prime1282154221 (by decide)
private theorem block16 : Covers 25314 50624 :=
  block 25314 50624 50625 50632 (by decide) (by decide) prime5126490049 (by decide)

/-- The finite range needed before the analytic estimate applies. -/
theorem checked_range (n : ℕ) (hn : n ≤ 44721) :
    ∃ x y : ℕ, n < x ∧ n < y ∧ Nat.Prime (x^2+y^2) ∧ x^2+y^2 ≤ 2*(2*n+1)^2 := by
  have left : Covers 0 99 := (append (append (append block0 block1) (append block2 block3)) (append (append block4 block5) (append block6 block7)))
  have right : Covers 100 50624 := (append (append (append block8 block9) (append block10 block11)) (append (append block12 block13) (append block14 (append block15 block16))))
  exact append left right n (Nat.zero_le _) (hn.trans (by decide))

end A263979FourierFinite

theorem OMA.solution : OMA.R_oeis_a263979_R2.H1 :=
  A263979FourierFinite.checked_range
