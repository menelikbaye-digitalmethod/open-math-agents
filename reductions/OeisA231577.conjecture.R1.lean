import FormalConjectures.OEIS.«231577»

/-!
# A231577: a verified prefix, a finite range, and the open tail

Zhi-Wei Sun conjectured that every `n > 1` is `x + y` with `x, y > 0` and `2 ^ x + y (y + 1) / 2`
prime. The lemma `prefix_pos` proves this in Lean for `2 ≤ n ≤ 60`, giving an explicit `x` for
each `n` and certifying the prime with `norm_num`.

* `H1` is the conjecture on the finite range `60 < n ≤ 20000`. A Miller–Rabin search found a
  witness for every such `n`; the largest least `x` needed is `1214`.
* `H2` is the open tail `n > 20000`.
-/

namespace OMA.R_OeisA231577_conjecture_R1

open OeisA231577

/-- One prime value `2 ^ x + y (y + 1) / 2` with `y = n - x` makes `a n` positive. -/
lemma pos_of (n x : ℕ) (hx : 1 ≤ x) (hxn : x < n)
    (hp : (2 ^ x + (n - x) * (n - x + 1) / 2).Prime) : 0 < a n := by
  unfold a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨x, Finset.mem_Ico.mpr ⟨hx, hxn⟩, by simp [hp]⟩

private lemma p2 : 0 < a 2 := pos_of 2 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p3 : 0 < a 3 := pos_of 3 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p4 : 0 < a 4 := pos_of 4 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p5 : 0 < a 5 := pos_of 5 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p6 : 0 < a 6 := pos_of 6 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p7 : 0 < a 7 := pos_of 7 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p8 : 0 < a 8 := pos_of 8 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p9 : 0 < a 9 := pos_of 9 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p10 : 0 < a 10 := pos_of 10 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p11 : 0 < a 11 := pos_of 11 5 (by norm_num) (by norm_num) (by norm_num)
private lemma p12 : 0 < a 12 := pos_of 12 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p13 : 0 < a 13 := pos_of 13 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p14 : 0 < a 14 := pos_of 14 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p15 : 0 < a 15 := pos_of 15 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p16 : 0 < a 16 := pos_of 16 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p17 : 0 < a 17 := pos_of 17 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p18 : 0 < a 18 := pos_of 18 8 (by norm_num) (by norm_num) (by norm_num)
private lemma p19 : 0 < a 19 := pos_of 19 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p20 : 0 < a 20 := pos_of 20 15 (by norm_num) (by norm_num) (by norm_num)
private lemma p21 : 0 < a 21 := pos_of 21 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p22 : 0 < a 22 := pos_of 22 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p23 : 0 < a 23 := pos_of 23 9 (by norm_num) (by norm_num) (by norm_num)
private lemma p24 : 0 < a 24 := pos_of 24 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p25 : 0 < a 25 := pos_of 25 8 (by norm_num) (by norm_num) (by norm_num)
private lemma p26 : 0 < a 26 := pos_of 26 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p27 : 0 < a 27 := pos_of 27 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p28 : 0 < a 28 := pos_of 28 6 (by norm_num) (by norm_num) (by norm_num)
private lemma p29 : 0 < a 29 := pos_of 29 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p30 : 0 < a 30 := pos_of 30 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p31 : 0 < a 31 := pos_of 31 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p32 : 0 < a 32 := pos_of 32 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p33 : 0 < a 33 := pos_of 33 7 (by norm_num) (by norm_num) (by norm_num)
private lemma p34 : 0 < a 34 := pos_of 34 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p35 : 0 < a 35 := pos_of 35 6 (by norm_num) (by norm_num) (by norm_num)
private lemma p36 : 0 < a 36 := pos_of 36 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p37 : 0 < a 37 := pos_of 37 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p38 : 0 < a 38 := pos_of 38 5 (by norm_num) (by norm_num) (by norm_num)
private lemma p39 : 0 < a 39 := pos_of 39 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p40 : 0 < a 40 := pos_of 40 6 (by norm_num) (by norm_num) (by norm_num)
private lemma p41 : 0 < a 41 := pos_of 41 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p42 : 0 < a 42 := pos_of 42 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p43 : 0 < a 43 := pos_of 43 5 (by norm_num) (by norm_num) (by norm_num)
private lemma p44 : 0 < a 44 := pos_of 44 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p45 : 0 < a 45 := pos_of 45 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p46 : 0 < a 46 := pos_of 46 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p47 : 0 < a 47 := pos_of 47 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p48 : 0 < a 48 := pos_of 48 6 (by norm_num) (by norm_num) (by norm_num)
private lemma p49 : 0 < a 49 := pos_of 49 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p50 : 0 < a 50 := pos_of 50 4 (by norm_num) (by norm_num) (by norm_num)
private lemma p51 : 0 < a 51 := pos_of 51 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p52 : 0 < a 52 := pos_of 52 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p53 : 0 < a 53 := pos_of 53 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p54 : 0 < a 54 := pos_of 54 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p55 : 0 < a 55 := pos_of 55 1 (by norm_num) (by norm_num) (by norm_num)
private lemma p56 : 0 < a 56 := pos_of 56 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p57 : 0 < a 57 := pos_of 57 3 (by norm_num) (by norm_num) (by norm_num)
private lemma p58 : 0 < a 58 := pos_of 58 8 (by norm_num) (by norm_num) (by norm_num)
private lemma p59 : 0 < a 59 := pos_of 59 2 (by norm_num) (by norm_num) (by norm_num)
private lemma p60 : 0 < a 60 := pos_of 60 6 (by norm_num) (by norm_num) (by norm_num)

/-- The conjecture for `2 ≤ n ≤ 60`, with explicit witnesses. -/
lemma prefix_pos (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 60) : 0 < a n := by
  interval_cases n
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29
  · exact p30
  · exact p31
  · exact p32
  · exact p33
  · exact p34
  · exact p35
  · exact p36
  · exact p37
  · exact p38
  · exact p39
  · exact p40
  · exact p41
  · exact p42
  · exact p43
  · exact p44
  · exact p45
  · exact p46
  · exact p47
  · exact p48
  · exact p49
  · exact p50
  · exact p51
  · exact p52
  · exact p53
  · exact p54
  · exact p55
  · exact p56
  · exact p57
  · exact p58
  · exact p59
  · exact p60

/-- The conjecture on the finite range `60 < n ≤ 20000`. -/
def H1 : Prop := ∀ n : ℕ, 60 < n → n ≤ 20000 → 0 < a n

/-- The open tail `n > 20000`. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OeisA231577.conjecture := by
  intro h1 h2 n hn
  by_cases hlt : n ≤ 60
  · exact prefix_pos n (by omega) hlt
  · by_cases hle : n ≤ 20000
    · exact h1 n (by omega) hle
    · exact h2 n (by omega)

end OMA.R_OeisA231577_conjecture_R1
