import FormalConjectures.ErdosProblems.«124»

/-!
The powers of 3, 4 and 7 are added in increasing order (`D e` is the base of the smallest unused
power, `G` keeps the next exponents and a bit mask of the sums found so far). `T`: every bit of the
mask is a sum of the required shape. `C`: from step 17 on, the mask contains all `n` with
`582 ≤ n` and `6 n + 3516 ≤ 3 * 3^a + 2 * 4^b + 7^c`.

Reused from the incumbent proof: the overall plan (greedy extension of an interval starting at 582
by the smallest next power, the invariant `6 U + 3516 ≤ 3 * 3^(a+1) + 2 * 4^(b+1) + 7^(c+1)`, the
initial interval checked by kernel evaluation of a bit mask built by shifts and compared with
`2^k - 1`), the required gap `3^a + 3501 ≤ 4^b ∨ 4^b + 2334 ≤ 3^a`, its proof by a finite check of
the residues of powers of 3 modulo a power of 2 times auxiliary primes including 59393, with the
power test by exponent 116 and the rewriting chain through `Nat.pow_mod` and `pow_right_comm`,
the extension of a representation by inserting a new exponent, and the final assembly.
New here: one recursive function replaces the mask functions and all separate extension lemmas, so
that the base case and the induction share one step; the gap check needs only exponents below 2048,
modulus 8192 * 296965, and the remainder modulo 3 (with a shift by 5000 that makes a bound on the
remainder unnecessary); periodicity comes from `Function.Periodic.map_mod_nat`.
-/

def D (e : ℕ → ℕ) := if 3^e 3 ≤ min (4^e 4) (7^e 7) then 3 else if 4^e 4 ≤ 7^e 7 then 4 else 7

def G : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (1, 1)
  | t+1 => let (e, M) := G t
    (e + Pi.single (D e) 1, M ||| M <<< D e^e (D e))

lemma C : ∀ t ≥ 17, let e := (G t).1; let S := 3*3^e 3+2*4^e 4+7^e 7; (t ≤ S ∧ 3^e 3%6 = 3 ∧ 4^e 4%24576 = 16384) ∧ ∀ n, 582 ≤ n → 6*n+3516 ≤ S → (G t).2.testBit n := by
  refine Nat.le_induction ⟨by decide +kernel, fun n k g => ?_⟩ fun t _ ⟨⟨d, a, b⟩, H⟩ => ?_
  · have := g.trans (by decide +kernel : _ ≤ 69258)
    have := congrArg (·.testBit (n-582)) (by decide +kernel : (G 17).2 >>> 582%2^10376 = 2^10376-1)
    simp at this
    grind
  simp [G, D]
  generalize (G t).1 = e, (G t).2 = M at *
  have : 3^e 3+3501 ≤ 4^e 4 ∨ 4^e 4+2334 ≤ 3^e 3 := by
    by_contra
    have h := (by decide +kernel : ∀ i < 2048, let r := (3^i+5000)%8192; r%3 = 1 → (3^i+5000-r)^116%296965 ≠ 1) (e 3%2048) (by omega)
    have u := Function.Periodic.map_mod_nat (f := (3^·%2432737280)) (a := 2048) (fun x => by simp [pow_add, Nat.mul_mod _ (3^2048), (by decide +kernel : 3^2048%2432737280 = 1)]) (e 3)
    have k x (h : x%296965 = 4^e 4%296965) : x^116%296965 = 1 := by rw [Nat.pow_mod, h, ← Nat.pow_mod, pow_right_comm, Nat.pow_mod]; norm_num
    have r : 3^e 3+5000 = 4^e 4+(3^(e 3%2048)+5000)%8192 := by omega
    refine h (by omega) (k _ ?_)
    clear h
    grind
  split_ifs <;> simp [pow_succ] <;> grind

lemma T (t) : ∀ n, (G t).2.testBit n → ∃ s : ℕ → Finset ℕ, (∀ d, (∀ i ∈ s d, 1 ≤ i) ∧ 0 < (G t).1 d ∧ ∀ i ∈ s d, i < (G t).1 d) ∧ ∑ i ∈ s 3, 3^i + ∑ i ∈ s 4, 4^i + ∑ i ∈ s 7, 7^i = n := by
  refine t.rec (fun n h => ⟨fun _ => ∅, by cases n <;> simp_all [G, Nat.testBit_succ]⟩) fun t i n h => ?_
  simp [G] at h ⊢
  generalize (G t).1 = e, (G t).2 = M at *
  have q : D e = 3 ∨ D e = 4 ∨ D e = 7 := by grind [D]
  generalize D e = d at *
  rcases h with h | ⟨l, h⟩ <;> obtain ⟨s, a, b⟩ := i _ h
  · exact ⟨s, by grind, b⟩
  refine ⟨fun j => if j = d then insert (e j) (s j) else s j, by grind, ?_⟩
  have k j : e j ∉ s j := fun h => ((a j).2.2 _ h).false
  rcases q with rfl|rfl|rfl <;> simp [k] <;> grind

theorem OMA.solution : type_of% @Erdos124.erdos124.ne_zero_three_four_seven :=
  Filter.eventually_atTop.2 ⟨582, fun n h =>
    let ⟨⟨k, _⟩, H⟩ := C (6*n+3516) (by omega)
    let ⟨s, a, b⟩ := T _ n (H n h k)
    ⟨_, ⟨_, ⟨s 3, (a 3).1, rfl⟩, _, ⟨s 4, (a 4).1, rfl⟩, rfl⟩, _, ⟨s 7, (a 7).1, rfl⟩, b⟩⟩
