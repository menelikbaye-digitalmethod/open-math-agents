import OMAStatements.S_arxiv_1807_00908

/-! A positive orbit may be certified by *meeting* a smaller positive orbit.
One inverse odd step eliminates the classes ±2 modulo 7. Two inverse odd
steps, first undoing three halvings and then two, eliminate four more
classes modulo 49. In the latter case the intermediate ancestor is larger
than the starting value, but the final ancestor is strictly smaller.
Three inverse odd steps give a smaller ancestor exactly eleven iterates away
in sixteen further classes modulo 343. -/
namespace OMA.R_arxiv_1807_00908_R2
open OMA.S_arxiv_1807_00908

def H1 : Prop := ∀ n : ℕ, n % 8 = 3 → n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m
def H2 : Prop := ∀ n : ℕ, n % 8 = 5 → n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m

lemma half (x : ℕ) : f (2*x) = x := by
  unfold f
  split_ifs <;> omega

lemma odd4 (x n : ℕ) (h : f x = 4*n) : f^[3] x = n := by
  change f (f (f x)) = n
  rw [h, show 4*n = 2*(2*n) by omega, half, half]

lemma odd8 (x n : ℕ) (h : f x = 8*n) : f^[4] x = n := by
  change f (f (f (f x))) = n
  rw [h, show 8*n = 2*(2*(2*n)) by omega, half, half, half]

lemma ancestor {m n k : ℕ} (hp : 0 < m) (hlt : m < n)
    (h : f^[k] m = n) : ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m :=
  ⟨m,hp,hlt,0,k,h.symm⟩

lemma odd16 (x y : ℕ) (h : f x = 16*y) : f^[5] x = y := by
  change f (f (f (f (f (x))))) = y
  rw [h, show 16*y = 2*(2*(2*(2*(y)))) by omega, half, half, half, half]

lemma ancestor343 (n : ℕ) (hr : n%343 ∈ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ f^[11] m = n := by
  let t := n/343
  have via8 (p q r : ℕ) (hp : 0 < 256*t+r) (hl : 256*t+r < n)
      (hi : f (256*t+r) = 4*(448*t+q))
      (hj : f (448*t+q) = 8*(392*t+p))
      (hk : f (392*t+p) = 8*n) :
      ∃ m : ℕ, 0 < m ∧ m < n ∧ f^[11] m = n := by
    refine ⟨_,hp,hl,?_⟩
    change f^[4+4+3] _ = _
    rw [Function.iterate_add_apply, odd4 _ _ hi, Function.iterate_add_apply, odd8 _ _ hj, odd8 _ _ hk]
  have via16 (p q r : ℕ) (hp : 0 < 256*t+r) (hl : 256*t+r < n)
      (hi : f (256*t+r) = 4*(448*t+q))
      (hj : f (448*t+q) = 4*(784*t+p))
      (hk : f (784*t+p) = 16*n) :
      ∃ m : ℕ, 0 < m ∧ m < n ∧ f^[11] m = n := by
    refine ⟨_,hp,hl,?_⟩
    change f^[5+3+3] _ = _
    rw [Function.iterate_add_apply, odd4 _ _ hi, Function.iterate_add_apply, odd4 _ _ hj, odd16 _ _ hk]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · apply via8 41 47 27 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via8 57 65 37 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via8 127 145 83 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via8 167 191 109 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via8 225 257 147 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via8 265 303 173 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via8 335 383 219 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via8 351 401 229 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 9 5 3 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 89 51 29 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 327 187 107 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 359 205 117 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 425 243 139 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 457 261 149 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 695 397 227 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via16 775 443 253 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega

lemma backward (n : ℕ) (h : ¬ (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ))) : ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m := by
  by_cases h2 : n % 7 = 2
  · let m := 4*(n/7)+1
    apply ancestor (m := m) (by dsimp [m]; omega) (by dsimp [m]; omega)
    exact odd4 _ _ (by unfold f; dsimp [m]; split_ifs <;> omega)
  by_cases h5 : n % 7 = 5
  · let m := 4*(n/7)+3
    apply ancestor (m := m) (by dsimp [m]; omega) (by dsimp [m]; omega)
    exact odd4 _ _ (by unfold f; dsimp [m]; split_ifs <;> omega)
  have hr : n%49 ∈ ([8,20,29,41] : List ℕ) := by
    by_contra hn
    exact h ⟨h2,h5,hn⟩
  let t := n/49
  have via (b c : ℕ) (lt : 32*t+c < n) (pos : 0 < 32*t+c)
      (h4 : f (32*t+c) = 4*(56*t+b)) (h8 : f (56*t+b) = 8*n) : ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m := by
    apply ancestor pos lt (k := 4+3)
    rw [Function.iterate_add_apply, odd4 _ _ h4, odd8 _ _ h8]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr
  · apply via 9 5 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via 23 13 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via 33 19 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via 47 27 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega

/-- The second odd step is followed by four halvings in these classes. -/
lemma forward64 (n : ℕ) (h : n%64 ∈ ([5,13,51,59] : List ℕ)) :
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m := by
  let t := n/64
  have via (b c : ℕ) (pos : 0 < 49*t+c) (lt : 49*t+c < n)
      (h4 : f n = 4*(112*t+b)) (h16 : f (112*t+b) = 16*(49*t+c)) :
      ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m := by
    refine ⟨_,pos,lt,5+3,0,?_⟩
    rw [Function.iterate_add_apply, odd4 _ _ h4]
    change f (f (f (f (f (112*t+b))))) = 49*t+c
    rw [h16, show 16*(49*t+c) = 2*(2*(2*(2*(49*t+c)))) by omega,half,half,half,half]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h
  · apply via 9 4 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via 23 10 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via 89 39 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega
  · apply via 103 45 <;> dsimp [t] <;> first | omega | unfold f; split_ifs <;> omega

lemma reaches_after_step {x : ℕ} (h : ∃ k : ℕ, f^[k] x = 1) :
    ∃ k : ℕ, f^[k] (f x) = 1 := by
  obtain ⟨k,h⟩ := h
  cases k with
  | zero =>
    change x = 1 at h
    subst x
    exact ⟨3,by decide⟩
  | succ k => exact ⟨k,h⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_00908.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hone : n = 1
    · exact ⟨0,hone⟩
    have hit : ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m := by
      by_cases h343 : n % 343 ∈ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ)
      · obtain ⟨m,hp,hl,hm⟩ := ancestor343 n h343
        exact ancestor hp hl hm
      by_cases hf : n%64 ∈ ([5,13,51,59] : List ℕ)
      · exact forward64 n hf
      by_cases hr : (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ))
      · by_cases h3 : n%8 = 3
        · exact h1 n h3 hf h343 hr
        by_cases h5 : n%8 = 5
        · exact h2 n h5 hf h343 hr
        by_cases he : n%2 = 0
        · exact ⟨n/2,by omega,by omega,1,0,by
            change f n = n/2
            unfold f; split_ifs <;> omega⟩
        have h8 : n%8 = 1 ∨ n%8 = 7 := by omega
        let m := f n / 8
        have eq : f n = 8*m := by
          dsimp [m]; unfold f; split_ifs <;> omega
        exact ⟨m,by dsimp [m]; unfold f; split_ifs <;> omega,
          by dsimp [m]; unfold f; split_ifs <;> omega,4,0,odd8 _ _ eq⟩
      · exact backward n hr
    obtain ⟨m,hp,hm,i,j,hij⟩ := hit
    have after (q : ℕ) : ∃ k : ℕ, f^[k] (f^[q] m) = 1 := by
      induction q with
      | zero => exact ih m hm hp
      | succ q hq => simpa only [Function.iterate_succ_apply'] using reaches_after_step hq
    obtain ⟨k,hk⟩ := after j
    exact ⟨k+i, by rw [Function.iterate_add_apply,hij,hk]⟩
end OMA.R_arxiv_1807_00908_R2
