import OMAStatements.S_oeis_a383595

/-!
The prime 59 at (2, 4) belongs to the prime square with lower-left corner
(0, 4) and side 2, and also to the one with lower-left corner (2, 0) and
side 4. For a side length of at least 7, a square extending west
has a factored corner label. For a square extending east, the residue
of the side length modulo 3 makes one of its other labels composite.
Checking the smaller squares gives exactly the two squares above.
-/

namespace Ulam383595

open OMA.S_oeis_a383595

def spiralLabel (c : ℤ × ℤ) : ℤ :=
  let r := max |c.1| |c.2|
  if c.2 = -r then (2*r+1)^2-r+c.1
  else if c.1 = -r then (2*r+1)^2-3*r-c.2
  else if c.2 = r then (2*r+1)^2-5*r-c.1
  else (2*r+1)^2-7*r+c.2

private theorem moves_succ (a : ℕ) :
    moves (a + 1) = moves a ++ List.replicate (a / 2 + 1) (dir a) := by
  simp [moves, List.range_succ]

private theorem moves_prefix {a b : ℕ} (h : a ≤ b) :
    ∃ tail : List (ℤ × ℤ), moves b = moves a ++ tail := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step b _ ih =>
    obtain ⟨tail, hh⟩ := ih
    exact ⟨tail ++ List.replicate (b / 2 + 1) (dir b), by
      rw [moves_succ, hh, List.append_assoc]⟩

private theorem le_moves_length (a : ℕ) : a ≤ (moves a).length := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [moves_succ, List.length_append, List.length_replicate]
    omega

private def scaled (t : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((t : ℤ) * v.1, (t : ℤ) * v.2)

private theorem sum_replicate_coords (t : ℕ) (v : ℤ × ℤ) :
    (List.replicate t v).sum = scaled t v := by
  induction t with
  | zero => apply Prod.ext <;> simp [scaled]
  | succ t ih =>
    rw [List.replicate_succ, List.sum_cons, ih]
    apply Prod.ext <;> simp [scaled, Nat.cast_succ] <;> ring

private theorem pos_in_run (a t : ℕ) (ht : t ≤ a / 2 + 1) :
    pos ((moves a).length + t) = (moves a).sum + scaled t (dir a) := by
  unfold pos
  have ha := le_moves_length a
  obtain ⟨tail, hh⟩ := moves_prefix
    (show a + 1 ≤ 2 * ((moves a).length + t) + 2 by omega)
  have hlen : (moves a).length + t ≤ (moves (a + 1)).length := by
    rw [moves_succ, List.length_append, List.length_replicate]
    omega
  rw [hh, List.take_append_of_le_length hlen, moves_succ,
    List.take_length_add_append, List.take_replicate, min_eq_left ht,
    List.sum_append, sum_replicate_coords]

private theorem run_e (r : ℕ) :
    moves (4*r+1) = moves (4*r) ++ List.replicate (2*r+1) ((1 : ℤ), (0 : ℤ)) := by
  rw [moves_succ]
  simp [dir, show (4*r)/2+1 = 2*r+1 by omega]

private theorem run_n (r : ℕ) :
    moves (4*r+2) = moves (4*r+1) ++ List.replicate (2*r+1) ((0 : ℤ), (1 : ℤ)) := by
  rw [show 4*r+2 = (4*r+1)+1 by omega, moves_succ]
  simp [dir, show (4*r+1)%4 = 1 by omega, show (4*r+1)/2+1 = 2*r+1 by omega]

private theorem run_w (r : ℕ) :
    moves (4*r+3) = moves (4*r+2) ++ List.replicate (2*r+2) ((-1 : ℤ), (0 : ℤ)) := by
  rw [show 4*r+3 = (4*r+2)+1 by omega, moves_succ]
  rw [show (4*r+2)/2+1 = 2*r+2 by omega]
  simp [dir, show (4*r+2)%4 = 2 by omega]

private theorem run_s (r : ℕ) :
    moves (4*(r+1)) = moves (4*r+3) ++ List.replicate (2*r+2) ((0 : ℤ), (-1 : ℤ)) := by
  rw [show 4*(r+1) = (4*r+3)+1 by omega, moves_succ]
  simp [dir, show (4*r+3)%4 = 3 by omega, show (4*r+3)/2+1 = 2*r+2 by omega]

private def blockStart (r : ℕ) : ℕ := 4*r^2+2*r

private theorem moves_len_four (r : ℕ) : (moves (4*r)).length = blockStart r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run_s, run_w, run_n, run_e]
    simp only [List.length_append, List.length_replicate, ih]
    unfold blockStart
    ring

private theorem moves_sum_four (r : ℕ) :
    (moves (4*r)).sum = (-(r : ℤ), -(r : ℤ)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run_s, run_w, run_n, run_e]
    apply Prod.ext <;>
      simp only [List.sum_append, sum_replicate_coords, ih, scaled, Prod.fst_add,
        Prod.snd_add, Nat.cast_succ, Nat.cast_mul] <;> ring

private theorem pos_e (r t : ℕ) (ht : t < 2*r+1) :
    pos (blockStart r + t) = (-(r : ℤ)+t, -(r : ℤ)) := by
  rw [← moves_len_four]
  rw [pos_in_run _ _ (by omega), moves_sum_four]
  apply Prod.ext <;> simp [scaled, dir]

private theorem pos_n (r t : ℕ) (ht : t < 2*r+1) :
    pos (blockStart r + (2*r+1) + t) = ((r : ℤ)+1, -(r : ℤ)+t) := by
  have hlen : (moves (4*r+1)).length = blockStart r + (2*r+1) := by
    rw [run_e, List.length_append, List.length_replicate, moves_len_four]
  rw [← hlen, pos_in_run _ _ (by omega), run_e, List.sum_append, moves_sum_four,
    sum_replicate_coords]
  apply Prod.ext <;>
    simp [scaled, dir, show (4*r+1)%4 = 1 by omega] <;> ring

private theorem pos_w (r t : ℕ) (ht : t < 2*r+2) :
    pos (blockStart r + (2*r+1) + (2*r+1) + t) =
      ((r : ℤ)+1-t, (r : ℤ)+1) := by
  have hlen : (moves (4*r+2)).length = blockStart r + (2*r+1) + (2*r+1) := by
    rw [run_n, run_e]
    simp [moves_len_four, Nat.add_assoc]
  rw [← hlen, pos_in_run _ _ (by omega), run_n, run_e]
  apply Prod.ext <;>
    simp [List.sum_append, moves_sum_four, scaled, dir,
      show (4*r+2)%4 = 2 by omega] <;> ring

private theorem pos_s (r t : ℕ) (ht : t < 2*r+2) :
    pos (blockStart r + (2*r+1) + (2*r+1) + (2*r+2) + t) =
      (-(r : ℤ)-1, (r : ℤ)+1-t) := by
  have hlen : (moves (4*r+3)).length =
      blockStart r + (2*r+1) + (2*r+1) + (2*r+2) := by
    rw [run_w, run_n, run_e]
    simp [moves_len_four, Nat.add_assoc]
  rw [← hlen, pos_in_run _ _ (by omega), run_w, run_n, run_e]
  apply Prod.ext <;>
    simp [List.sum_append, moves_sum_four, scaled, dir,
      show (4*r+3)%4 = 3 by omega] <;> ring

private theorem block_cover (k : ℕ) : ∃ r, blockStart r ≤ k ∧ k < blockStart (r+1) := by
  have h : ∃ r : ℕ, k < blockStart (r+1) := ⟨k, by
    unfold blockStart
    nlinarith [Nat.zero_le (k^2)]⟩
  let r := Nat.find h
  refine ⟨r, ?_, Nat.find_spec h⟩
  cases hr : r with
  | zero => simp [blockStart]
  | succ s =>
    have hlt : s < Nat.find h := by
      change s < r
      rw [hr]
      omega
    exact le_of_not_gt (Nat.find_min h hlt)

private theorem label_e (r t : ℕ) (ht : t < 2*r+1) :
    spiralLabel (-(r : ℤ)+t, -(r : ℤ)) = (blockStart r + t : ℕ) + (1 : ℤ) := by
  have hr : 0 ≤ (r : ℤ) := by positivity
  have hmax : max |-(r : ℤ)+t| |-(r : ℤ)| = (r : ℤ) := by
    rw [abs_of_nonpos (neg_nonpos.mpr hr), neg_neg, max_eq_right]
    exact abs_le.mpr ⟨by omega, by omega⟩
  simp only [spiralLabel, hmax, if_true, blockStart, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem label_n (r t : ℕ) (ht : t < 2*r+1) :
    spiralLabel ((r : ℤ)+1, -(r : ℤ)+t) =
      (blockStart r + (2*r+1) + t : ℕ) + (1 : ℤ) := by
  have hmax : max |(r : ℤ)+1| |-(r : ℤ)+t| = (r : ℤ)+1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℤ)+1), max_eq_left]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have h₁ : -(r : ℤ)+t ≠ -((r : ℤ)+1) := by omega
  have h₂ : (r : ℤ)+1 ≠ -((r : ℤ)+1) := by omega
  have h₃ : -(r : ℤ)+t ≠ (r : ℤ)+1 := by omega
  simp only [spiralLabel, hmax, if_neg h₁, if_neg h₂, if_neg h₃, blockStart,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem label_w (r t : ℕ) (ht : t < 2*r+2) :
    spiralLabel ((r : ℤ)+1-t, (r : ℤ)+1) =
      (blockStart r + (2*r+1) + (2*r+1) + t : ℕ) + (1 : ℤ) := by
  have hmax : max |(r : ℤ)+1-t| |(r : ℤ)+1| = (r : ℤ)+1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℤ)+1), max_eq_right]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have h₁ : (r : ℤ)+1 ≠ -((r : ℤ)+1) := by omega
  have h₂ : (r : ℤ)+1-t ≠ -((r : ℤ)+1) := by omega
  simp only [spiralLabel, hmax, if_neg h₁, if_neg h₂, if_true, blockStart,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem label_s (r t : ℕ) (ht : t < 2*r+2) :
    spiralLabel (-(r : ℤ)-1, (r : ℤ)+1-t) =
      (blockStart r + (2*r+1) + (2*r+1) + (2*r+2) + t : ℕ) + (1 : ℤ) := by
  have h₀ : -(r : ℤ)-1 = -((r : ℤ)+1) := by ring
  have hmax : max |-(r : ℤ)-1| |(r : ℤ)+1-t| = (r : ℤ)+1 := by
    rw [h₀, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (r : ℤ)+1), max_eq_left]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have h₁ : (r : ℤ)+1-t ≠ -((r : ℤ)+1) := by omega
  simp only [spiralLabel, hmax, if_neg h₁, if_pos h₀, blockStart, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem spiralLabel_pos (k : ℕ) : spiralLabel (pos k) = (k : ℤ)+1 := by
  obtain ⟨r, hlow, hhigh⟩ := block_cover k
  have hnext : blockStart (r+1) =
      blockStart r + (2*r+1) + (2*r+1) + (2*r+2) + (2*r+2) := by
    unfold blockStart
    ring
  rw [hnext] at hhigh
  by_cases he : k < blockStart r + (2*r+1)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hlow
    have ht : t < 2*r+1 := by omega
    rw [pos_e r t ht]
    exact label_e r t ht
  by_cases hn : k < blockStart r + (2*r+1) + (2*r+1)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    have ht : t < 2*r+1 := by omega
    rw [pos_n r t ht]
    exact label_n r t ht
  by_cases hw : k < blockStart r + (2*r+1) + (2*r+1) + (2*r+2)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    have ht : t < 2*r+2 := by omega
    rw [pos_w r t ht]
    exact label_w r t ht
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hw)
    have ht : t < 2*r+2 := by omega
    rw [pos_s r t ht]
    exact label_s r t ht

end Ulam383595

open OMA.S_oeis_a383595

namespace Ulam383595

theorem westLabel (s : ℤ) (hs : 7 ≤ s) :
    spiralLabel (2 - s, 4) = (s - 1) * (4 * s - 11) := by
  have hr : max |(2 : ℤ) - s| |(4 : ℤ)| = s - 2 := by
    rw [abs_of_nonpos (show (2 : ℤ) - s ≤ 0 by omega)]
    norm_num <;> omega
  have hn : (4 : ℤ) ≠ -(s - 2) := by omega
  have hx : (2 : ℤ) - s = -(s - 2) := by omega
  simp only [spiralLabel, hr, if_neg hn, if_pos hx]
  ring

theorem eastLabel (s : ℤ) (hs : 7 ≤ s) :
    spiralLabel (2 + s, 4) = 4*s^2 + 13*s + 15 := by
  have hr : max |(2 : ℤ) + s| |(4 : ℤ)| = 2 + s := by
    rw [abs_of_nonneg (show 0 ≤ (2 : ℤ) + s by omega)]
    norm_num <;> omega
  have hy : (4 : ℤ) ≠ -(2+s) := by omega
  have hx : 2+s ≠ -(2+s) := by omega
  have hyt : (4 : ℤ) ≠ 2+s := by omega
  simp only [spiralLabel, hr, if_neg hy, if_neg hx, if_neg hyt]
  ring

theorem northeastLabel (s : ℤ) (hs : 7 ≤ s) :
    spiralLabel (2 + s, 4 + s) = 4*s^2 + 30*s + 59 := by
  have hr : max |(2 : ℤ) + s| |(4 : ℤ) + s| = 4 + s := by
    rw [abs_of_nonneg (show 0 ≤ 2 + s by omega), abs_of_nonneg (show 0 ≤ 4 + s by omega)]
    exact max_eq_right (by omega)
  have hy : 4+s ≠ -(4+s) := by omega
  have hx : 2+s ≠ -(4+s) := by omega
  simp only [spiralLabel, hr, if_neg hy, if_neg hx, eq_self, if_true]
  ring

theorem southLabel (s : ℤ) (hs : 7 ≤ s) :
    spiralLabel (2, 4 - s) = 4*s^2 - 29*s + 55 := by
  have hr : max |(2 : ℤ)| |(4 : ℤ) - s| = s - 4 := by
    rw [abs_of_nonpos (show (4 : ℤ) - s ≤ 0 by omega)]
    norm_num <;> omega
  have hy : (4 : ℤ) - s = -(s-4) := by omega
  simp only [spiralLabel, hr, if_pos hy]
  ring

private theorem noPrimeFactor {m : ℕ} {a b : ℤ} (ha : 1 < a) (hb : 1 < b)
    (hm : (m : ℤ) = a*b) (hp : m.Prime) : False := by
  lift a to ℕ using (by omega : 0 ≤ a)
  lift b to ℕ using (by omega : 0 ≤ b)
  have h : m = a*b := by exact_mod_cast hm
  exact Nat.not_prime_mul (by omega : a ≠ 1) (by omega : b ≠ 1) (h ▸ hp)

private theorem noPrimeThree {m : ℕ} {v : ℤ} (hm : (m : ℤ) = v)
    (hv : 3 ∣ v) (hgt : 3 < v) (hp : m.Prime) : False := by
  rw [← hm] at hv hgt
  have hd : (3 : ℕ) ∣ m := by exact_mod_cast hv
  rcases hp.eq_one_or_self_of_dvd 3 hd with he | he <;> omega

private theorem eastDivThree (s : ℤ) (h : s % 3 ≠ 1) :
    (3 : ℤ) ∣ 4*s^2 + 13*s + 15 := by
  have hm := (Int.mod_modEq s 3).symm
  have h' := (((hm.pow 2).mul_left 4).add (hm.mul_left 13)).add_right 15
  apply Int.modEq_zero_iff_dvd.mp
  have hs : s % 3 = 0 ∨ s % 3 = 2 := by omega
  rcases hs with he | he <;> rw [he] at h' <;> exact h'.trans (by decide)

private theorem northeastDivThree (s : ℤ) (h : s % 3 = 1) :
    (3 : ℤ) ∣ 4*s^2 + 30*s + 59 := by
  have hm := (Int.mod_modEq s 3).symm
  have h' := (((hm.pow 2).mul_left 4).add (hm.mul_left 30)).add_right 59
  rw [h] at h'
  exact Int.modEq_zero_iff_dvd.mp (h'.trans (by decide))

private theorem southDivThree (s : ℤ) (h : s % 3 = 1) :
    (3 : ℤ) ∣ 4*s^2 - 29*s + 55 := by
  have hm := (Int.mod_modEq s 3).symm
  have h' := (((hm.pow 2).mul_left 4).sub (hm.mul_left 29)).add_right 55
  rw [h] at h'
  exact Int.modEq_zero_iff_dvd.mp (h'.trans (by decide))

/-- The other corners of a sufficiently large square through (2,4) cannot all carry primes. -/
theorem primeSquareBound
    (label_pos : ∀ k : ℕ, spiralLabel (pos k) = (k : ℤ) + 1)
    (anchor_pos : pos (59 - 1) = (2, 4))
    (q : ℤ × ℤ × ℕ) (hg : Good 59 q) : q.2.2 ≤ 6 := by
  rcases q with ⟨x, y, n⟩
  change n ≤ 6
  by_contra! hn
  have hs : (7 : ℤ) ≤ (n : ℤ) := by omega
  have getPrime : ∀ c ∈ corners (x, y, n), ∃ m : ℕ, m.Prime ∧ (m : ℤ) = spiralLabel c := by
    intro c hc
    obtain ⟨m, hp, hpos⟩ := hg.2.2 c hc
    refine ⟨m, hp, ?_⟩
    rw [← hpos, label_pos]
    have hm : 1 ≤ m := hp.one_lt.le
    omega
  have ha := hg.2.1
  rw [anchor_pos] at ha
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
  have notWest : ∀ m : ℕ, m.Prime → (m : ℤ) = spiralLabel (2 - (n : ℤ), 4) → False := by
    intro m hp he
    rw [westLabel _ hs] at he
    exact noPrimeFactor (by omega) (by omega) he hp
  have notEast : (n : ℤ) % 3 ≠ 1 →
      ∀ m : ℕ, m.Prime → (m : ℤ) = spiralLabel (2 + (n : ℤ), 4) → False := by
    intro hr m hp he
    rw [eastLabel _ hs] at he
    exact noPrimeThree he (eastDivThree _ hr) (by nlinarith [sq_nonneg (n : ℤ)]) hp
  have notNE : (n : ℤ) % 3 = 1 →
      ∀ m : ℕ, m.Prime → (m : ℤ) = spiralLabel (2 + (n : ℤ), 4 + (n : ℤ)) → False := by
    intro hr m hp he
    rw [northeastLabel _ hs] at he
    exact noPrimeThree he (northeastDivThree _ hr) (by nlinarith [sq_nonneg (n : ℤ)]) hp
  have notSouth : (n : ℤ) % 3 = 1 →
      ∀ m : ℕ, m.Prime → (m : ℤ) = spiralLabel (2, 4 - (n : ℤ)) → False := by
    intro hr m hp he
    rw [southLabel _ hs] at he
    exact noPrimeThree he (southDivThree _ hr) (by nlinarith [sq_nonneg ((n : ℤ)-7)]) hp
  obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ := ha
  · subst x
    subst y
    by_cases hmod : (n : ℤ) % 3 = 1
    · obtain ⟨m, hp, he⟩ := getPrime (2+(n : ℤ), 4+(n : ℤ)) (by simp [corners])
      exact notNE hmod m hp he
    · obtain ⟨m, hp, he⟩ := getPrime (2+(n : ℤ), 4) (by simp [corners])
      exact notEast hmod m hp he
  · have hx' : x = 2 - (n : ℤ) := by omega
    subst x
    subst y
    obtain ⟨m, hp, he⟩ := getPrime (2-(n : ℤ), 4) (by simp [corners])
    exact notWest m hp he
  · have hy' : y = 4 - (n : ℤ) := by omega
    subst x
    subst y
    by_cases hmod : (n : ℤ) % 3 = 1
    · obtain ⟨m, hp, he⟩ := getPrime (2, 4-(n : ℤ)) (by simp [corners])
      exact notSouth hmod m hp he
    · obtain ⟨m, hp, he⟩ := getPrime (2+(n : ℤ), 4) (by simp [corners])
      exact notEast hmod m hp he
  · have hx' : x = 2 - (n : ℤ) := by omega
    have hy' : y = 4 - (n : ℤ) := by omega
    subst x
    subst y
    obtain ⟨m, hp, he⟩ := getPrime (2-(n : ℤ), 4) (by simp [corners])
    exact notWest m hp he

end Ulam383595

open OMA.S_oeis_a383595

namespace A383595Witness

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem pos59 : pos 58 = (2, 4) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem pos61 : pos 60 = (0, 4) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem pos137 : pos 136 = (2, 6) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem pos139 : pos 138 = (0, 6) := by decide

theorem good59 : Good 59 (0, 4, 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · change pos 58 ∈ corners (0, 4, 2)
    rw [pos59]
    decide
  · intro c hc
    change c ∈ ([(0, 4), (2, 4), (0, 6), (2, 6)] : List (ℤ × ℤ)) at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨61, by norm_num, pos61⟩
    · exact ⟨59, by norm_num, pos59⟩
    · exact ⟨139, by norm_num, pos139⟩
    · exact ⟨137, by norm_num, pos137⟩

private noncomputable def smallSquares : Finset (ℤ × ℤ × ℕ) :=
  (Finset.Icc (-4 : ℤ) 2).product
    ((Finset.Icc (-2 : ℤ) 4).product (Finset.Icc (1 : ℕ) 6))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem classifySmall :
    ∀ q ∈ smallSquares, (2, 4) ∈ corners q →
      (∀ c ∈ corners q, (Ulam383595.spiralLabel c).toNat.Prime) →
      q = (0, 4, 2) ∨ q = (2, 0, 4) := by decide +kernel

private theorem smallSquareMem (q : ℤ × ℤ × ℕ) (hg : Good 59 q) :
    q ∈ smallSquares := by
  obtain ⟨x, y, s⟩ := q
  have hs := Ulam383595.primeSquareBound Ulam383595.spiralLabel_pos pos59 (x, y, s) hg
  have hs0 := hg.1
  have hm := hg.2.1
  change s ≤ 6 at hs
  change 1 ≤ s at hs0
  change pos 58 ∈ corners (x, y, s) at hm
  rw [pos59] at hm
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  have bounds : (-4 : ℤ) ≤ x ∧ x ≤ 2 ∧ (-2 : ℤ) ≤ y ∧ y ≤ 4 := by
    rcases hm with h | h | h | h <;> obtain ⟨hx, hy⟩ := h <;>
      exact ⟨by omega, by omega, by omega, by omega⟩
  rcases bounds with ⟨hxlo, hxhi, hylo, hyhi⟩
  simpa [smallSquares] using
    (show ((x ∈ Finset.Icc (-4 : ℤ) 2) ∧ y ∈ Finset.Icc (-2 : ℤ) 4 ∧
      s ∈ Finset.Icc (1 : ℕ) 6) from
      ⟨Finset.mem_Icc.mpr ⟨hxlo, hxhi⟩, Finset.mem_Icc.mpr ⟨hylo, hyhi⟩,
        Finset.mem_Icc.mpr ⟨hs0, hs⟩⟩)

theorem good59_classification (q : ℤ × ℤ × ℕ) (hg : Good 59 q) :
    q = (0, 4, 2) ∨ q = (2, 0, 4) := by
  apply classifySmall q (smallSquareMem q hg)
  · have ha := hg.2.1
    change pos 58 ∈ corners q at ha
    simpa only [pos59] using ha
  · intro c hc
    obtain ⟨m, hp, hm⟩ := hg.2.2 c hc
    rw [← hm, Ulam383595.spiralLabel_pos]
    have hmpos := hp.one_lt
    have he : (((m - 1 : ℕ) : ℤ) + 1).toNat = m := by omega
    rwa [he]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem pos11 : pos 10 = (2, 0) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem pos127 : pos 126 = (6, 0) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem pos131 : pos 130 = (6, 4) := by decide

private theorem otherGood59 : Good 59 (2, 0, 4) := by
  refine ⟨by decide, ?_, ?_⟩
  · change pos 58 ∈ corners (2, 0, 4)
    rw [pos59]
    decide
  · intro c hc
    change c ∈ ([(2, 0), (6, 0), (2, 4), (6, 4)] : List (ℤ × ℤ)) at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨11, by norm_num, pos11⟩
    · exact ⟨127, by norm_num, pos127⟩
    · exact ⟨59, by norm_num, pos59⟩
    · exact ⟨131, by norm_num, pos131⟩

theorem good59Squares :
    {q : ℤ × ℤ × ℕ | Good 59 q} = {(0, 4, 2), (2, 0, 4)} := by
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact good59_classification q
  · rintro (rfl | rfl)
    · exact good59
    · exact otherGood59

end A383595Witness

open OMA.S_oeis_a383595 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383595.main) := by
  intro h
  have hfinite : {q : ℤ × ℤ × ℕ | Good 59 q}.Finite := by
    rw [A383595Witness.good59Squares]
    exact (Set.finite_singleton (2, 0, 4)).insert (0, 4, 2)
  exact h 59 (by norm_num) ⟨(0, 4, 2), A383595Witness.good59⟩ hfinite
