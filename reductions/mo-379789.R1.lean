import OMAStatements.S_mo_379789

namespace OMA.R_mo_379789_R1


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Identify the primes used in the certificates by their prime-counting indices. -/
lemma prime_at (i : ℕ) (hi : i < 38) :
    Nat.nth Nat.Prime i = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] : List ℕ)[i]! := by
  have at_count (k p : ℕ) (h : Nat.count Nat.Prime p = k) (hp : p.Prime) :
      Nat.nth Nat.Prime k = p := h ▸ Nat.nth_count hp
  interval_cases i <;> apply at_count <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Exact square roots and positive exponent vectors for two disjoint intervals. -/
lemma finite_witness (n : ℕ) (h : 3 ≤ n ∧ n ≤ 14 ∨ 33 ≤ n ∧ n ≤ 38) :
    ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      ∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1) = y ^ 2 := by
  have cert (m : ℕ) (hm : m ≤ 38) (e : List ℕ) (y : ℕ)
      (hx : ∀ k : Fin m, 0 < e[k.val]!)
      (hsq : (∏ k : Fin m, (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] : List ℕ)[k.val]! ^ e[k.val]! - 1)) = y^2) :
      ∃ (x : Fin m → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
        ∏ k : Fin m, (Nat.nth Nat.Prime k ^ x k - 1) = y ^ 2 := by
    refine ⟨fun k => e[k.val]!, y, hx, ?_⟩
    simpa only [fun (k : Fin m) => prime_at k.val (lt_of_lt_of_le k.isLt hm)] using hsq
  rcases h with ⟨hl,hu⟩ | ⟨hl,hu⟩ <;> interval_cases n
  · exact cert 3 (by decide) [2, 1, 2] 12 (by decide) (by decide)
  · exact cert 4 (by decide) [2, 1, 1, 1] 12 (by decide) (by decide)
  · exact cert 5 (by decide) [9, 12, 4, 4, 1] 63772800 (by decide) (by decide)
  · exact cert 6 (by decide) [6, 4, 1, 2, 1, 2] 40320 (by decide) (by decide)
  · exact cert 7 (by decide) [1, 4, 1, 4, 4, 3, 2] 84326400 (by decide) (by decide)
  · exact cert 8 (by decide) [1, 1, 1, 1, 1, 1, 1, 2] 5760 (by decide) (by decide)
  · exact cert 9 (by decide) [10, 4, 3, 4, 1, 1, 2, 1, 2] 2828390400 (by decide) (by decide)
  · exact cert 10 (by decide) [10, 4, 6, 2, 4, 3, 1, 1, 2, 1] 2898534481920 (by decide) (by decide)
  · exact cert 11 (by decide) [10, 6, 6, 3, 6, 1, 1, 1, 2, 1, 4] 18238814401167360 (by decide) (by decide)
  · exact cert 12 (by decide) [10, 4, 1, 12, 4, 3, 2, 4, 1, 3, 2, 6] 2688003030964981137408000 (by decide) (by decide)
  · exact cert 13 (by decide) [10, 1, 1, 12, 4, 3, 2, 4, 1, 3, 2, 6, 1] 2688003030964981137408000 (by decide) (by decide)
  · exact cert 14 (by decide) [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2] 1277337600 (by decide) (by decide)
  · exact cert 33 (by decide) [1, 8, 1, 1, 1, 1, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2] 98617866585934262072965595136000000 (by decide) (by decide)
  · exact cert 34 (by decide) [1, 8, 1, 1, 1, 1, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 98617866585934262072965595136000000 (by decide) (by decide)
  · exact cert 35 (by decide) [1, 8, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 109465831910387030900991810600960000000 (by decide) (by decide)
  · exact cert 36 (by decide) [1, 8, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 4, 1, 1, 2, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1094658319103870309009918106009600000000 (by decide) (by decide)
  · exact cert 37 (by decide) [1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] 711527907417515700856446768906240000000 (by decide) (by decide)
  · exact cert 38 (by decide) [1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 4, 2, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 51230009334061130461664167361249280000000 (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- Reduce the exponent modulo a verified period of a unit. -/
lemma power_period (p m t e : ℕ) (h : p ^ t ≡ 1 [MOD m]) :
    p ^ e ≡ p ^ (e % t) [MOD m] := by
  calc
    p ^ e = p ^ (e % t) * (p ^ t) ^ (e / t) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ p ^ (e % t) * 1 ^ (e / t) [MOD m] := (h.pow _).mul_left _
    _ = _ := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The single distinguished factor at 47 forces a multiple of 11 or 23 in any witness. -/
lemma forced_exponent {n : ℕ} (hl : 15 ≤ n) (hu : n ≤ 32)
    (x : Fin n → ℕ) (y : ℕ) (hx : ∀ k, 0 < x k)
    (hsq : (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2) :
    23 ∣ x ⟨14, by omega⟩ ∨ ∃ k : Fin n, k.val ≠ 14 ∧ 11 ∣ x k := by
  let a : Fin n := ⟨14, by omega⟩
  let f (k : Fin n) := Nat.nth Nat.Prime k ^ x k - 1
  have p23 : Nat.Prime 23 := by decide
  have pa : Nat.nth Nat.Prime a = 47 := prime_at 14 (by decide)
  by_contra! bad
  obtain ⟨ha, hbad⟩ := bad
  have fac : f a = 47 ^ x a - 1 := by simp [f, pa]
  have div1 : 23 ∣ f a := by
    rw [fac]
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp
    simpa using (show 1 ≡ 47 [MOD 23] by decide).pow (x a)
  have div2 : ¬ 529 ∣ f a := by
    rw [fac]
    intro h
    have eqv := (Nat.modEq_iff_dvd' (Nat.one_le_pow (x a) 47 (by decide))).mpr h
    have red := power_period 47 529 23 (x a) (by decide)
    have table : ∀ r : Fin 23, r.val ≠ 0 → ¬ (1 ≡ 47^r.val [MOD 529]) := by decide
    exact table ⟨x a % 23, Nat.mod_lt _ (by decide)⟩
      (fun hz => ha (Nat.dvd_of_mod_eq_zero hz)) (eqv.trans red)
  have others (k : Fin n) (hk : k ≠ a) : ¬ 23 ∣ f k := by
    let p := Nat.nth Nat.Prime k
    have pk : 1 ≤ p := (Nat.prime_nth_prime k.val).one_lt.le
    have hk' : k.val ≠ 14 := fun e => hk (Fin.ext e)
    have info : ∀ i : Fin 32, i.val ≠ 14 →
        let q := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] : List ℕ)[i.val]!
        q = 23 ∨ ((q^22 ≡ 1 [MOD 23]) ∧
          ∀ r : Fin 22, ¬ 11 ∣ r.val → ¬ (1 ≡ q^r.val [MOD 23])) := by decide
    have H := info ⟨k.val, lt_of_lt_of_le k.isLt hu⟩ hk'
    change ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] : List ℕ)[k.val]! = 23 ∨ _ at H
    rw [← prime_at k.val (by omega)] at H
    intro hd
    have eqv : 1 ≡ p ^ x k [MOD 23] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pk)).mpr hd
    rcases H with he | ⟨period,table⟩
    · change p = 23 at he
      rw [he] at eqv
      have zero : 23 ∣ 23 ^ x k := dvd_pow_self _ (hx k).ne'
      exact (by decide : ¬ 1 ≡ 0 [MOD 23]) (eqv.trans (Nat.modEq_zero_iff_dvd.mpr zero))
    · have hr : ¬ 11 ∣ x k % 22 := by
        intro hh
        apply hbad k hk'
        omega
      exact table ⟨x k % 22, Nat.mod_lt _ (by decide)⟩ hr
        (eqv.trans (power_period p 23 22 _ period))
  let s := Finset.univ.erase a
  have hy : (∏ k ∈ s, f k) * f a = y ^ 2 :=
    (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ a)).trans hsq
  have dy : 23 ∣ y := p23.dvd_of_dvd_pow (hy ▸ dvd_mul_of_dvd_right div1 _)
  have h529 : 529 ∣ (∏ k ∈ s, f k) * f a := hy ▸ (pow_dvd_pow_of_dvd dy 2)
  have cop : Nat.Coprime 23 (∏ k ∈ s, f k) :=
    Nat.coprime_prod_right_iff.mpr fun k h => p23.coprime_iff_not_dvd.mpr
      (others k (Finset.mem_erase.mp h).1)
  exact div2 ((cop.pow_left 2).dvd_of_dvd_mul_left h529)

/-- The finite gap. The exponent restriction is necessary by `forced_exponent`. -/
def H1 : Prop := ∀ n : ℕ, (h : 15 ≤ n) → n ≤ 32 →
  ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
    (23 ∣ x ⟨14, by omega⟩ ∨ ∃ k : Fin n, k.val ≠ 14 ∧ 11 ∣ x k) ∧
    (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y ^ 2

/-- In the tail, only indices with no removable square suffix need separate witnesses. -/
def H2 : Prop := ∀ n : ℕ, 39 ≤ n →
    (∀ m : ℕ, 3 ≤ m → m < n → ¬ ∃ z : ℕ,
      (∏ j : Fin (n-m), (Nat.nth Nat.Prime (m+j.val) - 1)) = z^2) →
    ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y ^ 2

lemma append_square {m t : ℕ} (x : Fin m → ℕ) (y z : ℕ)
    (hx : ∀ k, 0 < x k)
    (hy : (∏ k : Fin m, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2)
    (hz : (∏ j : Fin t, (Nat.nth Nat.Prime (m+j.val) - 1)) = z^2) :
    ∃ (w : Fin (m+t) → ℕ) (v : ℕ), (∀ k, 0 < w k) ∧
      (∏ k : Fin (m+t), (Nat.nth Nat.Prime k ^ w k - 1)) = v^2 := by
  refine ⟨Fin.append x (fun _ => 1), y*z, ?_, ?_⟩
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa using hx i
    · intro j
      simp
  · rw [Fin.prod_univ_add]
    simpa [Fin.append_left, Fin.append_right, mul_pow] using congrArg₂ (·*·) hy hz

theorem main : H1 → H2 → type_of% @OMA.S_mo_379789.main := by
  intro hgap htail n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases finite : 3 ≤ n ∧ n ≤ 14 ∨ 33 ≤ n ∧ n ≤ 38
    · exact finite_witness n finite
    by_cases gap : 15 ≤ n ∧ n ≤ 32
    · obtain ⟨x,y,hx,_,hy⟩ := hgap n gap.1 gap.2
      exact ⟨x,y,hx,hy⟩
    by_cases sf : ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ ∃ z : ℕ,
        (∏ j : Fin (n-m), (Nat.nth Nat.Prime (m+j.val) - 1)) = z^2
    · obtain ⟨m,hm,hlt,z,hz⟩ := sf
      obtain ⟨x,y,hx,hy⟩ := ih m hlt (by omega)
      have he : m + (n-m) = n := by omega
      let W (t : ℕ) : Prop := ∃ (w : Fin t → ℕ) (v : ℕ), (∀ k, 0 < w k) ∧
        (∏ k : Fin t, (Nat.nth Nat.Prime k ^ w k - 1)) = v^2
      exact Eq.mp (congrArg W he) (append_square x y z hx hy hz)
    · exact htail n (by omega) (fun m hm hlt ex => sf ⟨m,hm,hlt,ex⟩)

end OMA.R_mo_379789_R1
