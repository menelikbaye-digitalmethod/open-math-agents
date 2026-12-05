import OMAStatements.S_oeis_a005150

-- Conjectures: Bill McEachen and Ya-Ping Lu, OEIS A005150. Statement: @jrflga.
-- Conway atom data: https://en.wikipedia.org/wiki/Look-and-say_sequence#Cosmological_decay
-- Proof: @my-other-github-account (Hermes), https://github.com/my-other-github-account/oeis-a005150-proof
namespace OMA.S_oeis_a005150
open Filter
open scoped Topology


def atomsL : List (List ℕ) := [[2, 2], [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2], [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2], [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2], [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2], [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2], [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2], [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 2], [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 2], [1, 2, 3, 2, 2, 2, 1, 1, 2], [3, 1, 1, 3, 3, 2, 2, 1, 1, 2], [1, 1, 1, 3, 2, 2, 2, 1, 1, 2], [1, 3, 2, 2, 1, 1, 2], [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2], [1, 1, 1, 3, 1, 2, 2, 1, 1, 2], [1, 3, 2, 1, 1, 2], [3, 1, 1, 2], [1, 1, 1, 2], [1, 2], [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 1, 1, 2], [1, 3, 2, 1, 1, 3, 1, 2], [3, 1, 1, 3, 2], [1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2], [1, 3, 1, 2, 2, 1, 1, 2], [3, 2, 1, 1, 2], [1, 1, 1, 3, 3, 1, 1, 2], [1, 3, 1, 1, 1, 2], [3, 1, 2], [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 3, 2], [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 2, 2, 2], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2], [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2], [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2], [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2], [1, 3, 2, 1, 1, 2, 2, 1, 1, 2], [3, 1, 1, 2, 1, 1, 2], [1, 1, 1, 2, 1, 3, 3], [1, 2, 3, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1], [1, 3, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1], [3, 1, 1, 3, 2, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1], [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 1, 1], [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 3, 1, 2, 2, 1], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 1, 1], [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1], [3, 1, 1, 3, 1, 1, 2, 2, 1, 1], [1, 1, 1, 3, 1, 2, 2, 1], [1, 3, 2, 1, 1], [3, 1, 1, 2, 2, 2, 1], [1, 3, 2, 2, 1, 1, 3, 3, 1, 2, 2, 1, 1], [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 1], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1], [1, 3, 2, 1, 1, 3, 2, 1], [3, 1, 1, 3, 1, 1], [1, 1, 1, 3, 1], [1, 3, 2, 1, 1, 3, 3, 1, 1, 2], [3, 1, 1, 3, 1, 1, 1, 2], [1, 1, 1, 3, 1, 2], [1, 3, 2], [3, 1, 1, 3, 3, 2], [1, 1, 1, 3, 2, 2, 2], [1, 3, 2, 2, 1, 1, 3, 3, 1, 1, 2], [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2], [1, 3, 2, 1, 1, 3, 2], [3, 1, 1, 3, 1, 1, 2, 2, 2], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 3, 1, 1, 2], [1, 3, 2, 1, 1, 3, 1, 1, 1, 2], [3, 1, 1, 3, 1, 2], [1, 1, 1, 3, 2], [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3], [3, 1, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 3, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3], [1, 3, 2, 1, 1, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3], [3, 1, 1, 3, 1, 1, 2, 2, 1, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3], [1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3], [1, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3], [3, 1, 1, 2, 1, 1, 2, 3, 2, 2, 2, 1, 1, 3], [1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3], [1, 2, 3, 2, 2, 2, 1, 1, 3], [3, 1, 1, 3, 3, 2, 2, 1, 1, 3], [1, 1, 1, 3, 2, 2, 2, 1, 1, 3], [1, 3, 2, 2, 1, 1, 3], [3, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3], [1, 1, 1, 3, 1, 2, 2, 1, 1, 3], [1, 3, 2, 1, 1, 3], [3, 1, 1, 3], [1, 1, 1, 3], [1, 3], [3]]
def decaysL : List (List ℕ) := [[0], [71, 90, 0, 19, 2], [1], [31, 19, 2], [3], [4], [5], [6], [7], [8], [9], [60, 10], [11], [12], [66, 13], [14], [15], [16], [17], [18], [66, 90, 0, 19, 26], [20], [21], [22], [23, 13], [24], [25], [29, 26], [27], [28], [62, 19, 88, 0, 19, 29], [66, 30], [31, 10], [32], [33], [34], [35], [36], [37, 91], [38, 0, 19, 42], [67, 39], [40], [41], [62, 19, 42], [66, 43], [44], [45], [46], [47], [48], [60, 49], [62, 19, 50], [66, 51], [52], [53], [54], [55], [56, 0, 19, 26], [57], [58], [59], [60, 19, 29], [61], [62, 19, 26], [66, 63], [64], [65], [66, 60], [67, 19, 26], [68], [69], [70], [71, 90, 0, 19, 73], [72], [31, 19, 73], [74], [75], [76], [77], [78], [79], [80], [60, 81], [82], [83], [66, 84], [85], [86], [87], [88], [89], [90]]
def nbrsL : List (List ℕ) := [[14, 15, 16, 17, 18, 19, 64, 65, 66], [27, 28, 29, 64, 65, 66], [27, 28, 29, 64, 65, 66], [28, 64, 66], [29, 64, 65], [27, 65, 66], [28, 64, 66], [29, 64, 65], [27, 65, 66], [28, 52, 64, 66], [29, 52, 53, 64, 65, 85], [27, 53, 54, 65, 66], [28, 31, 52, 54, 55, 64, 66], [3, 20, 29, 31, 53, 55, 56, 64, 65, 67, 74], [21, 27, 56, 65, 68], [22, 28, 57, 66, 69], [23, 29, 58, 67, 70, 85], [24, 27, 40, 59, 71, 86], [1, 25, 28, 41, 60, 72, 87], [2, 26, 29, 42, 50, 73, 88], [60], [11], [12], [13], [3, 4, 21, 32, 54, 57, 65, 66, 75], [4, 5, 14, 22, 33, 44, 55, 58, 66, 76, 85], [5, 6, 14, 15, 23, 34, 45, 56, 59, 77, 86], [6, 15, 24], [7, 16, 25], [8, 17, 26], [9, 18], [10, 19], [86], [87], [88], [89], [90], [91], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [7, 15, 16, 35, 46, 78], [8, 16, 17, 36, 47, 79], [9, 17, 18, 37, 48, 80], [10, 18, 19, 38, 49, 81], [18], [19], [57, 60, 87], [11, 58, 61, 82, 88], [12, 59, 62, 83, 89], [13, 30, 43, 51, 60, 63, 84, 90], [19, 39], [46, 87], [47, 88], [48, 89], [49, 90], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]]
def atom (i : ℕ) : List ℕ := atomsL.getD i []
def decay (i : ℕ) : List ℕ := decaysL.getD i []
def neighbors (i : ℕ) : List ℕ := nbrsL.getD i []
def allowed (i j : ℕ) := (neighbors i).contains j
def chain : List ℕ → Bool
  | i :: j :: l => allowed i j && chain (j :: l)
  | _ => true

def pars : List (List ℕ) := [[0, 1, 20, 30, 39, 57, 72], [2], [1, 3], [4], [5], [6], [7], [8], [9], [10], [11, 32], [12], [13], [14, 24], [15], [16], [17], [18], [19], [1, 3, 20, 30, 30, 39, 43, 51, 57, 61, 63, 68, 72, 74], [21], [22], [23], [24], [25], [26], [20, 27, 57, 63, 68], [28], [29], [27, 30, 61], [31], [3, 32, 74], [33], [34], [35], [36], [37], [38], [39], [40], [41], [42], [39, 43], [44], [45], [46], [47], [48], [49], [50], [51], [52], [53], [54], [55], [56], [57], [58], [59], [60], [11, 50, 61, 67, 82], [62], [30, 43, 51, 63], [64], [65], [66], [14, 20, 31, 44, 52, 64, 67, 85], [40, 68], [69], [70], [71], [1, 72], [73], [72, 74], [75], [76], [77], [78], [79], [80], [81], [82], [83], [84], [85], [86], [87], [88], [30, 89], [90], [1, 20, 72, 91], [38]]
def startV : List ℤ := [13, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 5, 3, 6, 2, 2, 3, 8, 5, 8, 1, 2, 2, 3, 7, 4, 6, 3, 1, 6, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 4, 4, 5, 1, 2, 4, 5, 5, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0]
def coeff73 : List ℤ := [6, -3, 0, -9, -2, 5, 3, 6, -7, -4, 2, 9, 10, -6, -19, -10, 14, 22, -3, -13, -13, 10, 9, 1, -14, -5, 5, -5, 12, 12, -1, -4, -3, -16, 4, 9, -10, 8, 0, 5, 12, -20, -11, -2, 14, 18, -1, -5, -16, -4, 3, -5, 8, 9, 8, -1, -13, -7, 1, 6, 3, 0, 0, 0, -2, -3, -1, 3, 4, 0, -2, -2, 0, 1]
def seedList : List ℕ := [71, 49]
def countVec (l : List ℕ) : List ℤ := (List.range 92).map (fun i => (l.count i : ℤ))
def stepV (v : List ℤ) : List ℤ := pars.map fun l => (l.map fun i => v[i]!).sum

def stepF (v : List ℤ) : List ℤ :=
  match v with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: r1 => match r1 with
    | x23 :: x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: x32 :: x33 :: x34 :: x35 :: x36 :: x37 :: x38 :: x39 :: x40 :: x41 :: x42 :: x43 :: x44 :: x45 :: r2 => match r2 with
      | x46 :: x47 :: x48 :: x49 :: x50 :: x51 :: x52 :: x53 :: x54 :: x55 :: x56 :: x57 :: x58 :: x59 :: x60 :: x61 :: x62 :: x63 :: x64 :: x65 :: x66 :: x67 :: x68 :: r3 => match r3 with
        | x69 :: x70 :: x71 :: x72 :: x73 :: x74 :: x75 :: x76 :: x77 :: x78 :: x79 :: x80 :: x81 :: x82 :: x83 :: x84 :: x85 :: x86 :: x87 :: x88 :: x89 :: x90 :: x91 :: [] => ((x0 + (x1 + (x20 + (x30 + (x39 + (x57 + (x72 + (0)))))))) :: (x2 + (0)) :: (x1 + (x3 + (0))) :: (x4 + (0)) :: (x5 + (0)) :: (x6 + (0)) :: (x7 + (0)) :: (x8 + (0)) :: (x9 + (0)) :: (x10 + (0)) :: (x11 + (x32 + (0))) :: (x12 + (0)) :: (x13 + (0)) :: (x14 + (x24 + (0))) :: (x15 + (0)) :: (x16 + (0)) :: (x17 + (0)) :: (x18 + (0)) :: (x19 + (0)) :: (x1 + (x3 + (x20 + (x30 + (x30 + (x39 + (x43 + (x51 + (x57 + (x61 + (x63 + (x68 + (x72 + (x74 + (0))))))))))))))) :: (x21 + (0)) :: (x22 + (0)) :: (x23 + (0)) :: (x24 + (0)) :: (x25 + (0)) :: (x26 + (0)) :: (x20 + (x27 + (x57 + (x63 + (x68 + (0)))))) :: (x28 + (0)) :: (x29 + (0)) :: (x27 + (x30 + (x61 + (0)))) :: (x31 + (0)) :: (x3 + (x32 + (x74 + (0)))) :: (x33 + (0)) :: (x34 + (0)) :: (x35 + (0)) :: (x36 + (0)) :: (x37 + (0)) :: (x38 + (0)) :: (x39 + (0)) :: (x40 + (0)) :: (x41 + (0)) :: (x42 + (0)) :: (x39 + (x43 + (0))) :: (x44 + (0)) :: (x45 + (0)) :: (x46 + (0)) :: (x47 + (0)) :: (x48 + (0)) :: (x49 + (0)) :: (x50 + (0)) :: (x51 + (0)) :: (x52 + (0)) :: (x53 + (0)) :: (x54 + (0)) :: (x55 + (0)) :: (x56 + (0)) :: (x57 + (0)) :: (x58 + (0)) :: (x59 + (0)) :: (x60 + (0)) :: (x11 + (x50 + (x61 + (x67 + (x82 + (0)))))) :: (x62 + (0)) :: (x30 + (x43 + (x51 + (x63 + (0))))) :: (x64 + (0)) :: (x65 + (0)) :: (x66 + (0)) :: (x14 + (x20 + (x31 + (x44 + (x52 + (x64 + (x67 + (x85 + (0))))))))) :: (x40 + (x68 + (0))) :: (x69 + (0)) :: (x70 + (0)) :: (x71 + (0)) :: (x1 + (x72 + (0))) :: (x73 + (0)) :: (x72 + (x74 + (0))) :: (x75 + (0)) :: (x76 + (0)) :: (x77 + (0)) :: (x78 + (0)) :: (x79 + (0)) :: (x80 + (0)) :: (x81 + (0)) :: (x82 + (0)) :: (x83 + (0)) :: (x84 + (0)) :: (x85 + (0)) :: (x86 + (0)) :: (x87 + (0)) :: (x88 + (0)) :: (x30 + (x89 + (0))) :: (x90 + (0)) :: (x1 + (x20 + (x72 + (x91 + (0))))) :: (x38 + (0)) :: [])
        | _ => stepV v
      | _ => stepV v
    | _ => stepV v
  | _ => stepV v

set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem stepF_eq (v : List ℤ) (hv : v.length = 92) : stepF v = stepV v := by
  iterate 92 (cases v with | nil => simp at hv | cons _ v => ?_)
  cases v with
  | cons _ _ => simp only [List.length_cons] at hv; omega
  | nil => rfl

theorem stepF_len (u : List ℤ) (hu : u.length = 92) : (stepF u).length = 92 := by
  rw [stepF_eq u hu, stepV, List.length_map]; decide

theorem repeat_stepV_len : ∀ k (v : List ℤ), v.length = 92 → (Nat.repeat stepV k v).length = 92
  | 0, _, hv => hv
  | k + 1, v, hv => by have h := repeat_stepV_len k v hv; rw [Nat.repeat, ← stepF_eq _ h]; exact stepF_len _ h

theorem repeat_stepF : ∀ k (v : List ℤ), v.length = 92 → Nat.repeat stepF k v = Nat.repeat stepV k v
  | 0, _, _ => rfl
  | k + 1, v, hv => by rw [Nat.repeat, Nat.repeat, repeat_stepF k v hv, stepF_eq _ (repeat_stepV_len k v hv)]

set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem seed8 : (Nat.digits 10 (a 8)).reverse = [71, 49].flatMap atom := by decide +kernel
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem step_all_check : (List.range 92).all (fun i => decide (describe (atom i) = (decay i).flatMap atom)) = true := by decide +kernel
theorem atom_step (i : ℕ) (h : i < 92) : describe (atom i) = (decay i).flatMap atom :=
  of_decide_eq_true (List.all_eq_true.1 step_all_check i (List.mem_range.2 h))
theorem seed_chain : chain [71, 49] = true := by decide +kernel
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem decay_chain_check : (List.range 92).all (fun i => chain (decay i) && (decay i).all (· < 92) && !(decay i).isEmpty) = true := by decide +kernel
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem boundary_check : (List.range 92).all (fun i => (neighbors i).all (fun j => (atom i).getLast? != (atom j).head? && allowed ((decay i).getLast!) ((decay j).head!))) = true := by decide +kernel
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem seed_advanceF : Nat.repeat stepF 17 (countVec seedList) = startV := by decide +kernel
theorem seed_advance : Nat.repeat stepV 17 (countVec seedList) = startV := by
  have hlen : (countVec seedList).length = 92 := by decide
  rw [← repeat_stepF 17 (countVec seedList) hlen]; exact seed_advanceF

abbrev Vect := ℕ → ℤ
def liftV (v : List ℤ) : Vect := fun i => v[i]?.getD 0
def trans : Vect →ₗ[ℤ] Vect where
  toFun f i := (((pars[i]?.getD []).map f)).sum
  map_add' f g := by
    funext i; change (((pars[i]?.getD []).map (fun j => f j + g j))).sum = ((pars[i]?.getD []).map f).sum + ((pars[i]?.getD []).map g).sum
    induction pars[i]?.getD [] with | nil => simp | cons j l ih => simp_all [add_add_add_comm]
  map_smul' a f := by
    funext i; change (((pars[i]?.getD []).map (fun j => a * f j))).sum = a * ((pars[i]?.getD []).map f).sum
    induction pars[i]?.getD [] with | nil => simp | cons j l ih => simp_all [mul_add]
theorem lift_step (v : List ℤ) : liftV (stepV v) = trans (liftV v) := by
  funext i; simp only [liftV, stepV, List.getElem?_map, trans, LinearMap.coe_mk, AddHom.coe_mk]
  cases pars[i]? with | none => simp | some l => simp [getElem!_def, Option.getD]; rfl

def scEval (h : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, n => c * h n + scEval h cs (n + 1)
def obs (g : Vect →ₗ[ℤ] ℤ) (v : List ℤ) (n : ℕ) := g ((trans ^ n) (liftV v))

abbrev cv (l : List ℕ) := liftV (countVec l)
theorem cv_at (l : List ℕ) (i : ℕ) : cv l i = if i < 92 then (l.count i : ℤ) else 0 := by
  simp only [cv, liftV, countVec, List.getElem?_map]
  by_cases h : i < 92 <;> simp [h]
theorem cv_app (a b : List ℕ) : cv (a ++ b) = cv a + cv b := by
  funext i; simp only [Pi.add_apply, cv_at]; split <;> simp [List.count_append]
theorem cv_nil : cv [] = 0 := by funext i; simp [cv_at]
def rowOK (i j : ℕ) := decide ((decay i).count j = (pars[j]?.getD []).count i)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem row_all_check : (List.range 92).all (fun i => (List.range 92).all (rowOK i)) = true := by decide +kernel
theorem row_cert (i : ℕ) (hi : i < 92) : (List.range 92).all (rowOK i) = true :=
  List.all_eq_true.1 row_all_check i (List.mem_range.2 hi)
theorem tally (l : List ℕ) (i : ℕ) (hi : i < 92) : (l.map (cv [i])).sum = (l.count i : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, cv_at, List.count_cons]
    by_cases h : a = i
    · subst a; simp [hi, add_comm]
    · simp [h, Ne.symm h]
theorem cv_single (i : ℕ) (hi : i < 92) : cv (decay i) = trans (cv [i]) := by
  funext j; change cv (decay i) j = ((pars[j]?.getD []).map (cv [i])).sum
  rw [tally _ i hi, cv_at]; split
  · rename_i hj; exact_mod_cast of_decide_eq_true (List.all_eq_true.mp (row_cert i hi) j (List.mem_range.mpr hj))
  · rename_i hj; have hl : pars.length = 92 := by decide
    rw [List.getElem?_eq_none (by omega : pars.length ≤ j)]; rfl
theorem cv_decay (l : List ℕ) (h : ∀ i ∈ l, i < 92) : cv (l.flatMap decay) = trans (cv l) := by
  induction l with
  | nil => simp [cv_nil]
  | cons i l ih =>
    have h₁ := cv_single i (h _ (by simp)); have h₂ := ih (fun j hj => h j (by simp [hj]))
    rw [List.flatMap_cons, cv_app, h₁, h₂, ← map_add, ← cv_app]; rfl

private def push (d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1, d)]
  | (c, e) :: r => if d = e then (c + 1, e) :: r else (1, d) :: (c, e) :: r
private theorem runs_first (d : ℕ) (l : List ℕ) : ∃ c r, runs (d :: l) = (c, d) :: r := by
  change ∃ c r, push d (runs l) = (c, d) :: r; cases runs l with
  | nil => exact ⟨1, [], rfl⟩
  | cons p r => obtain ⟨c, e⟩ := p; by_cases h : d = e <;> simp [push, h]
private theorem push_append (d : ℕ) (p : ℕ × ℕ) (r s : List (ℕ × ℕ)) : push d ((p :: r) ++ s) = push d (p :: r) ++ s := by
  obtain ⟨c, e⟩ := p; by_cases h : d = e <;> simp [push, h]
theorem runs_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) : runs (l ++ r) = runs l ++ runs r := by
  induction l with
  | nil => simp [runs]
  | cons d l ih => cases l with
    | nil => cases r with
      | nil => rfl
      | cons e r => have hd : d ≠ e := (by simpa using h); obtain ⟨c, t, ht⟩ := runs_first e r; change push d (runs (e :: r)) = [(1, d)] ++ runs (e :: r); rw [ht]; simp [push, hd]
    | cons e l => have hh : (e :: l).getLast? ≠ r.head? := (by simpa using h); obtain ⟨c, t, ht⟩ := runs_first e l; change push d (runs ((e :: l) ++ r)) = push d (runs (e :: l)) ++ runs r; rw [ih hh, ht, push_append]
theorem describe_sep (l r : List ℕ) (h : l.getLast? ≠ r.head?) : describe (l ++ r) = describe l ++ describe r := by simp [describe, runs_sep l r h]

def ids : ℕ → List ℕ | 0 => seedList | n + 1 => (ids n).flatMap decay
abbrev GoodIDs (l : List ℕ) := ∀ i ∈ l, i < 92
theorem decay_info (i : ℕ) (hi : i < 92) : chain (decay i) = true ∧ GoodIDs (decay i) ∧ decay i ≠ [] := by
  simpa [and_assoc, List.all_eq_true, GoodIDs] using List.all_eq_true.mp decay_chain_check i (List.mem_range.mpr hi)
theorem ids_good (n : ℕ) : GoodIDs (ids n) := by
  induction n with | zero => decide +kernel | succ n ih => intro i hi; obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hi; exact (decay_info j (ih j hj)).2.1 i h
theorem ids_cv (n : ℕ) : cv (ids n) = (trans ^ n) (cv seedList) := by
  induction n with | zero => rfl | succ n ih => rw [ids, cv_decay _ (ids_good n), ih, pow_succ']; rfl
theorem lift_iter (v : List ℤ) (n : ℕ) : liftV (Nat.repeat stepV n v) = (trans ^ n) (liftV v) := by
  induction n generalizing v with | zero => rfl | succ n ih => rw [Nat.repeat, lift_step, ih, pow_succ']; rfl
theorem ids_from25 (n : ℕ) : cv (ids (n + 17)) = (trans ^ n) (liftV startV) := by
  rw [ids_cv, pow_add, Module.End.mul_apply, ← seed_advance, lift_iter]

abbrev Rel (i j : ℕ) := allowed i j = true
theorem chain_iff : ∀ l : List ℕ, chain l = true ↔ l.IsChain Rel
  | [] => by simp [chain]
  | [_] => by simp [chain]
  | i :: j :: l => by rw [chain, Bool.and_eq_true, chain_iff (j :: l), List.isChain_cons_cons]
theorem bound_info {i j : ℕ} (hi : i < 92) (_hj : j < 92) (h : Rel i j) : (atom i).getLast? ≠ (atom j).head? ∧ Rel (decay i).getLast! (decay j).head! := by
  simpa [Rel, h] using List.all_eq_true.mp (List.all_eq_true.mp boundary_check i (List.mem_range.mpr hi)) j (by simpa [Rel, allowed] using h)
theorem keep_chain : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.flatMap decay).IsChain Rel
  | [], _, _ => by simp
  | [i], hg, _ => by simpa using (chain_iff _).1 (decay_info i (hg i (by simp))).1
  | i :: j :: l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc
    have hi := hg i (by simp); have hj := hg j (by simp); have hdi := (decay_info i hi).2.2; have hdj := (decay_info j hj).2.2
    rw [List.flatMap_cons]; apply List.IsChain.append ((chain_iff _).mp (decay_info i hi).1) (keep_chain (j :: l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht)
    intro x hx y hy; have hb := (bound_info hi hj hij).2; simp [List.flatMap_cons, hdj] at hy
    cases ei : decay i with | nil => contradiction | cons u us => cases ej : decay j with | nil => contradiction | cons v vs => simp_all [List.getLast?_eq_some_getLast, List.getLast!]; assumption
theorem ids_chain (n : ℕ) : (ids n).IsChain Rel := by induction n with | zero => exact (chain_iff _).mp seed_chain | succ n ih => exact keep_chain _ (ids_good n) ih

theorem alphabet_check : (List.range 92).all (fun i => !(atom i).isEmpty && (atom i).all (fun d => 0 < d && d < 4)) = true := by decide +kernel
theorem alphabet (i : ℕ) (hi : i < 92) : atom i ≠ [] ∧ ∀ d ∈ atom i, 0 < d ∧ d < 4 := by
  simpa [List.all_eq_true] using List.all_eq_true.mp alphabet_check i (List.mem_range.mpr hi)
theorem describe_word : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → describe (l.flatMap atom) = (l.flatMap decay).flatMap atom
  | [], _, _ => rfl
  | [i], hg, _ => by simpa using atom_step i (hg i (by simp))
  | i :: j :: l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc; have hi := hg i (by simp); have hj := hg j (by simp)
    have h : (atom i).getLast? ≠ ((j :: l).flatMap atom).head? := by rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (alphabet j hj).1]; exact (bound_info hi hj hij).1
    rw [List.flatMap_cons, describe_sep _ _ h, atom_step i hi, describe_word (j :: l) (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]; simp [List.flatMap_cons]
theorem word_digit {l : List ℕ} (hg : GoodIDs l) {d : ℕ} (hd : d ∈ l.flatMap atom) : 0 < d ∧ d < 4 := by
  obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd; exact (alphabet i (hg i hi)).2 d hd
theorem ids_digits (n : ℕ) : (Nat.digits 10 (a (8 + n))).reverse = (ids n).flatMap atom := by
  induction n with | zero => exact seed8 | succ n ih =>
    have ha : a (8 + (n + 1)) = say (a (8 + n)) := by unfold a; rw [show 8 + (n + 1) - 1 = (8 + n - 1) + 1 by omega, Function.iterate_succ_apply']
    rw [ha, say, ih, describe_word _ (ids_good n) (ids_chain n)]
    change (Nat.digits 10 (Nat.ofDigits 10 ((ids (n + 1)).flatMap atom).reverse)).reverse = _
    rw [Nat.digits_ofDigits, List.reverse_reverse]
    · decide
    · intro d hd; have hh := word_digit (ids_good _) (List.mem_reverse.mp hd); omega
    · intro h _; have hh := word_digit (ids_good _) (List.mem_reverse.mp (List.getLast_mem h)); omega

def weight (w : ℕ → ℤ) : Vect →ₗ[ℤ] ℤ := ∑ i ∈ Finset.range 92, w i • LinearMap.proj i
theorem weight_at (w : ℕ → ℤ) (v : Vect) : weight w v = ∑ i ∈ Finset.range 92, w i * v i := by simp [weight, LinearMap.sum_apply]
theorem weight_cv (w : ℕ → ℤ) (l : List ℕ) (hg : GoodIDs l) : weight w (cv l) = (l.map w).sum := by
  induction l with | nil => simp [cv_nil] | cons a l ih =>
    have h := hg a (by simp); have h' := ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    rw [show a :: l = [a] ++ l by rfl, cv_app, map_add, h']; change _ + _ = w a + _; congr 1
    rw [weight_at]; trans w a * cv [a] a
    · exact Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr h) fun b _ hba => by simp [cv_at, Ne.symm hba]
    · simp [cv_at, h]
def digitsL (i : ℕ) : ℤ := (atom i).length
def digitsC (d i : ℕ) : ℤ := (atom i).count d
theorem sum_len (l : List ℕ) : (l.map digitsL).sum = ((l.flatMap atom).length : ℤ) := by induction l <;> simp_all [digitsL]
theorem sum_c (d : ℕ) (l : List ℕ) : (l.map (digitsC d)).sum = ((l.flatMap atom).count d : ℤ) := by induction l <;> simp_all [digitsC, List.count_append]
theorem len_obs (n : ℕ) : obs (weight digitsL) startV n = (len (a (25 + n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_len, ← ids_digits, List.length_reverse, show 8 + (n + 17) = 25 + n by omega]; rfl
theorem c_obs (d n : ℕ) : obs (weight (digitsC d)) startV n = (c d (a (25 + n)) : ℤ) := by
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_c, ← ids_digits, List.count_reverse, show 8 + (n + 17) = 25 + n by omega]; rfl

def diff (l : List ℕ) := (l.zip l.tail).countP (fun p => p.1 != p.2)
def nr (l : List ℕ) := diff l + (if l = [] then 0 else 1)
theorem nr_nil : nr [] = 0 := rfl
theorem nr_cons2 (a b : ℕ) (l : List ℕ) : nr (a :: b :: l) = nr (b :: l) + (if a = b then 0 else 1) := by
  by_cases h : a = b <;> simp [nr, diff, List.zip_cons_cons, h]
theorem nr_sep (a b : List ℕ) (h : a.getLast? ≠ b.head?) : nr (a ++ b) = nr a + nr b := by
  induction a with | nil => simp [nr_nil] | cons u a ih => cases a with
    | nil => cases b with | nil => simp [nr_nil] | cons w b => have hw : u ≠ w := (by simpa using h); change nr (u :: w :: b) = 1 + nr (w :: b); simp [nr_cons2, hw, Nat.add_comm]
    | cons w a => have ih' := ih (by simpa using h); change nr (u :: w :: (a ++ b)) = nr (u :: w :: a) + nr b; rw [nr_cons2, nr_cons2]; change nr (w :: (a ++ b)) = _ at ih'; omega
def digitsD (i : ℕ) : ℤ := nr (atom i).reverse
theorem sum_d : ∀ l : List ℕ, GoodIDs l → l.IsChain Rel → (l.map digitsD).sum = (nr (l.flatMap atom).reverse : ℤ)
  | [], _, _ => by simp [nr_nil]
  | [i], _, _ => by simp [digitsD]
  | i :: j :: l, hg, hc => by
    obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hc; have hi := hg i (by simp); have hj := hg j (by simp)
    have h : ((j :: l).flatMap atom).reverse.getLast? ≠ (atom i).reverse.head? := by
      rw [List.getLast?_reverse, List.head?_reverse, List.flatMap_cons, List.head?_append_of_ne_nil _ (alphabet j hj).1]; exact Ne.symm (bound_info hi hj hij).1
    rw [List.map_cons, List.sum_cons, sum_d _ (fun k hk => hg k (List.mem_cons_of_mem _ hk)) ht]
    change _ = (nr ((atom i ++ (j :: l).flatMap atom).reverse) : ℤ); rw [List.reverse_append, nr_sep _ _ h]; simp [digitsD, add_comm]

theorem ids_ne_nil (n : ℕ) : ids n ≠ [] := by
  induction n with | zero => decide | succ n ih =>
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ih; obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (decay_info a (ids_good n a ha)).2.2
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a, ha, hb⟩ : b ∈ (ids n).flatMap decay)
theorem dc_obs (n : ℕ) : obs (weight digitsD) startV n = (DC (a (25 + n)) : ℤ) + 1 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (ids_ne_nil (n + 17))
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (alphabet a (ids_good _ a ha)).1
  have hn := List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a, ha, hd⟩ : d ∈ (ids (n + 17)).flatMap atom)
  have hh := ids_digits (n + 17); rw [show 8 + (n + 17) = 25 + n by omega] at hh
  rw [obs, ← ids_from25, weight_cv _ _ (ids_good _), sum_d _ (ids_good _) (ids_chain _), nr, if_neg (by simpa using hn), ← hh, List.reverse_reverse]; rfl

def heval {R : Type*} [Ring R] (x : R) : List ℤ → R | [] => 0 | a :: l => (a : R) + x * heval x l
theorem heval_coe (x : ℚ) (l : List ℤ) : heval (x : ℝ) l = (heval x l : ℚ) := by induction l <;> simp_all [heval]
theorem heval_cts (l : List ℤ) : Continuous (fun x : ℝ => heval x l) := by
  induction l with | nil => exact continuous_const | cons _ _ ih => exact continuous_const.add (continuous_id.mul ih)
def lb : ℚ := 1303577269034296 / 10 ^ 15
def ub : ℚ := 1303577269034297 / 10 ^ 15
theorem ep_lo : heval lb coeff73 < 0 := by decide +kernel
theorem ep_hi : 0 < heval ub coeff73 := by decide +kernel
theorem root_exists : ∃ x ∈ Set.Icc (lb : ℝ) (ub : ℝ), heval x coeff73 = 0 := by
  apply intermediate_value_Icc (by exact_mod_cast (by decide +kernel : lb ≤ ub)) (heval_cts coeff73).continuousOn
  rw [heval_coe, heval_coe]; exact ⟨by exact_mod_cast le_of_lt ep_lo, by exact_mod_cast le_of_lt ep_hi⟩

def evalS (h : ℕ → ℝ) : List ℤ → ℕ → ℝ | [], _ => 0 | c :: p, n => c * h n + evalS h p (n + 1)
def applyQ (x : ℝ) (h : ℕ → ℝ) : List ℤ → ℕ → ℝ | [], _ => 0 | _ :: p, n => heval x p * h n + applyQ x h p (n + 1)
theorem cast_evalS (h : ℕ → ℤ) (p : List ℤ) (n : ℕ) : evalS (fun j => (h j : ℝ)) p n = (scEval h p n : ℝ) := by
  induction p generalizing n with | nil => simp [evalS, scEval] | cons _ _ ih => simp [evalS, scEval, ih]
theorem div_id (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h p n - heval x p * h n = applyQ x h p (n + 1) - x * applyQ x h p n := by
  induction p generalizing n with | nil => simp [applyQ, evalS, heval] | cons _ _ ih => simp only [evalS, heval, applyQ]; linarith only [ih (n + 1)]
theorem projection_rule (x : ℝ) (h : ℕ → ℝ) (p : List ℤ) (hx : heval x p = 0) (hh : ∀ n, evalS h p n = 0) (n : ℕ) :
    applyQ x h p n = applyQ x h p 0 * x ^ n := by
  induction n with | zero => simp | succ n ih => have he := div_id x h p n; rw [hx, hh] at he; rw [pow_succ]; linear_combination x * ih - he

def plusP : List ℤ → List ℤ → List ℤ | [], b => b | a, [] => a | a :: p, b :: q => (a + b) :: plusP p q
theorem plusP_eval (h : ℕ → ℝ) (p q : List ℤ) (n : ℕ) : evalS h (plusP p q) n = evalS h p n + evalS h q n := by
  induction p generalizing q n with
  | nil => simp [plusP, evalS]
  | cons a p ih => cases q with | nil => simp [plusP, evalS] | cons b q => simp [plusP, evalS, ih]; ring
theorem scaleP_eval (h : ℕ → ℝ) (a : ℤ) (p : List ℤ) (n : ℕ) : evalS h (p.map (a * ·)) n = a * evalS h p n := by
  induction p generalizing n with | nil => simp [evalS] | cons _ _ ih => simp [evalS, ih]; ring
def timesP (p : List ℤ) : List ℤ → List ℤ | [] => [] | a :: q => plusP (p.map (a * ·)) (0 :: timesP p q)
theorem timesP_zero (h : ℕ → ℝ) (p q : List ℤ) (hp : ∀ n, evalS h p n = 0) (n : ℕ) : evalS h (timesP p q) n = 0 := by
  induction q generalizing n with | nil => rfl | cons _ _ ih => simp [timesP, plusP_eval, scaleP_eval, evalS, hp, ih]
theorem powP_eval (h : ℕ → ℝ) (k n : ℕ) : evalS h (List.replicate k 0 ++ [1]) n = h (n + k) := by
  induction k generalizing n with | zero => simp [evalS] | succ k ih => rw [List.replicate_succ, List.cons_append, evalS, ih]; simp only [Int.cast_zero, zero_mul, zero_add]; congr 1; omega
def remP : List ℤ := [-15618, -4083, -3252, 21030, 21166, 3300, -5242, -19664, 3230, 12730, 4617, -19879, -41158, -15938, 37176, 54316, 5316, -53065, -32764, 8553, 40363, 4808, -19530, -17595, 22947, 30436, 10416, 21008, -15260, -42612, -30196, -12756, -1947, 40165, 20057, -7589, 20008, -5658, -3968, -16348, -43654, 18801, 42579, 38012, -7234, -52373, -37377, -15768, 29514, 32910, 17497, 26455, -631, -23755, -39002, -27354, 12916, 27955, 18849, -1083, -8642, -6613, -5072, -3910, 2219, 9461, 9881, -258, -10553, -8068, -1022, 4429, 3372]
def quotP : List ℤ := [2603, 1982, 1533, 1166, 896, 689, 525, 401, 311, 236, 179, 142, 103, 83, 59, 49, 32, 28, 18, 15, 9, 9, 4, 4, 2, 2, 0, 1]
theorem reduce_check : plusP remP (timesP coeff73 quotP) = List.replicate 100 0 ++ [1] := by decide +kernel
theorem reduce_time (h : ℕ → ℝ) (hp : ∀ n, evalS h coeff73 n = 0) (n : ℕ) : h (n + 100) = evalS h remP n := by
  rw [← powP_eval h 100 n, ← reduce_check, plusP_eval, timesP_zero _ _ _ hp, add_zero]

abbrev RI := ℚ × ℚ
def encl (a : RI) (x : ℝ) := (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)
def pt (a : ℚ) : RI := (a, a)
def iadd (a b : RI) : RI := (a.1 + b.1, a.2 + b.2)
def imul (a b : RI) : RI :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)),
   max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))
theorem encl_pt (a : ℚ) : encl (pt a) (a : ℝ) := ⟨le_rfl, le_rfl⟩
theorem encl_add {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (iadd a b) (x + y) := by
  obtain ⟨ha, hb⟩ := h; obtain ⟨hc, hd⟩ := k; simp only [encl, iadd, Rat.cast_add]; constructor <;> linarith
theorem encl_mul {a b : RI} {x y : ℝ} (h : encl a x) (k : encl b y) : encl (imul a b) (x * y) := by
  obtain ⟨ha, hb⟩ := h; obtain ⟨hc, hd⟩ := k
  simp only [encl, imul, Rat.cast_min, Rat.cast_max, Rat.cast_mul, min_le_iff, le_max_iff]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · constructor
    · by_cases hc' : 0 ≤ (b.1 : ℝ)
      · exact Or.inl (Or.inl (mul_le_mul ha hc hc' hx))
      · exact Or.inr (Or.inl (le_trans (mul_nonpos_of_nonneg_of_nonpos (hx.trans hb) (le_of_not_ge hc')) (mul_nonneg hx hy)))
    · exact Or.inr (Or.inr (mul_le_mul hb hd hy (hx.trans hb)))
  · constructor
    · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_right hb (hc.trans hy)) (mul_le_mul_of_nonneg_left hc hx)))
    · by_cases hd' : (b.2 : ℝ) ≤ 0
      · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonneg_left hd hx) (mul_le_mul_of_nonpos_right ha hd')))
      · exact Or.inr (Or.inr (le_trans (mul_nonpos_of_nonneg_of_nonpos hx hy) (mul_nonneg (hx.trans hb) (le_of_not_ge hd'))))
  · constructor
    · exact Or.inl (Or.inr (le_trans (mul_le_mul_of_nonpos_left hd (ha.trans hx)) (mul_le_mul_of_nonneg_right ha hy)))
    · by_cases hc' : 0 ≤ (b.1 : ℝ)
      · exact Or.inr (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonneg_right hb hc')))
      · exact Or.inl (Or.inl (le_trans (mul_nonpos_of_nonpos_of_nonneg hx hy) (mul_nonneg_of_nonpos_of_nonpos (ha.trans hx) (le_of_not_ge hc'))))
  · constructor
    · by_cases hd' : (b.2 : ℝ) ≤ 0
      · exact Or.inr (Or.inr (le_trans (mul_le_mul_of_nonpos_right hb hd') (mul_le_mul_of_nonpos_left hd hx)))
      · exact Or.inl (Or.inr (le_trans (mul_nonpos_of_nonpos_of_nonneg (ha.trans hx) (le_of_not_ge hd')) (mul_nonneg_of_nonpos_of_nonpos hx hy)))
    · exact Or.inl (Or.inl (le_trans (mul_le_mul_of_nonpos_left hc hx) (mul_le_mul_of_nonpos_right ha (hc.trans hy))))

def denomQ (x : ℝ) (p : List ℤ) := applyQ x (fun n => x ^ n) p 0
noncomputable def amplitude (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := applyQ x h p 0 / denomQ x p
theorem evalS_pow (x : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => x ^ n) p n = heval x p * x ^ n := by
  induction p generalizing n with | nil => simp [evalS, heval] | cons _ _ ih => simp only [evalS, heval, ih, pow_succ]; ring
theorem evalS_sub (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : evalS (fun n => h n - A * g n) p n = evalS h p n - A * evalS g p n := by
  induction p generalizing n with | nil => simp [evalS] | cons _ _ ih => simp only [evalS, ih]; ring
theorem applyQ_sub (x : ℝ) (h g : ℕ → ℝ) (A : ℝ) (p : List ℤ) (n : ℕ) : applyQ x (fun n => h n - A * g n) p n = applyQ x h p n - A * applyQ x g p n := by
  induction p generalizing n with | nil => simp [applyQ] | cons _ _ ih => simp only [applyQ, ih]; ring
noncomputable def residual (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) := fun n => h n - amplitude x p h * x ^ n
theorem residual_laws (x : ℝ) (p : List ℤ) (h : ℕ → ℝ) (hx : heval x p = 0) (hd : denomQ x p ≠ 0) (hh : ∀ n, evalS h p n = 0) :
    (∀ n, evalS (residual x p h) p n = 0) ∧ (∀ n, applyQ x (residual x p h) p n = 0) := by
  have hz (n : ℕ) : evalS (residual x p h) p n = 0 := by unfold residual; rw [evalS_sub h (fun n => x ^ n), evalS_pow, hx, hh]; ring
  refine ⟨hz, fun n => ?_⟩; rw [projection_rule x _ p hx hz]; suffices H : applyQ x (residual x p h) p 0 = 0 by simp [H]
  unfold residual; rw [applyQ_sub x h (fun n => x ^ n)]; change _ - (_ / denomQ x p) * denomQ x p = 0; rw [div_mul_cancel₀ _ hd, sub_self]

def qList (x : ℝ) : List ℤ → List ℝ | [] => [] | _ :: p => heval x p :: qList x p
def dotS (h : ℕ → ℝ) : List ℝ → ℕ → ℝ | [], _ => 0 | c :: l, n => c * h n + dotS h l (n + 1)
theorem dotQ (h : ℕ → ℝ) (x : ℝ) (p : List ℤ) (n : ℕ) : dotS h (qList x p) n = applyQ x h p n := by
  induction p generalizing n with | nil => rfl | cons _ _ ih => simp [qList, dotS, applyQ, ih]
theorem dotZ (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : dotS h (p.map (Int.cast : ℤ → ℝ)) n = evalS h p n := by
  induction p generalizing n with | nil => rfl | cons _ _ ih => simp [dotS, evalS, ih]
def diffC (u v : List ℝ) := List.zipWith (fun a b => a - 3372 * b) u v
theorem diffC_eval (h : ℕ → ℝ) (u v : List ℝ) (he : u.length = v.length) (n : ℕ) : dotS h (diffC u v) n = dotS h u n - 3372 * dotS h v n := by
  induction u generalizing v n with
  | nil => obtain rfl : v = [] := (by simpa using he.symm); simp [diffC, dotS]
  | cons _ _ ih => cases v with | nil => simp at he | cons _ _ => change (_ - 3372 * _) * h n + dotS h (diffC _ _) (n + 1) = _; rw [ih _ (by simpa using he)]; simp [dotS]; ring
def padded := remP ++ [0]
def ec (x : ℝ) := diffC (padded.map Int.cast) (qList x coeff73)
theorem q_len (x : ℝ) (p : List ℤ) : (qList x p).length = p.length := by induction p <;> simp_all [qList]
theorem pad_eval (h : ℕ → ℝ) (p : List ℤ) (n : ℕ) : evalS h (p ++ [0]) n = evalS h p n := by
  induction p generalizing n with | nil => simp [evalS] | cons _ _ ih => simp [evalS, ih]
theorem ec_rule (x : ℝ) (e : ℕ → ℝ) (hp : ∀ n, evalS e coeff73 n = 0) (hq : ∀ n, applyQ x e coeff73 n = 0) (n : ℕ) : e (n + 100) = dotS e (ec x) n := by
  rw [ec, diffC_eval, dotQ, dotZ, hq, mul_zero, sub_zero, padded, pad_eval, reduce_time e hp]; rw [List.length_map, q_len]; decide +kernel

def normC (r : ℝ) : List ℝ → ℝ | [] => 0 | a :: p => |a| + r * normC r p
theorem dot_bound (r C : ℝ) (_hr : 0 ≤ r) (_hC : 0 ≤ C) (e : ℕ → ℝ) (p : List ℝ) (n : ℕ) (hh : ∀ j < p.length, |e (n + j)| ≤ C * r ^ (n + j)) : |dotS e p n| ≤ C * r ^ n * normC r p := by
  induction p generalizing n with | nil => simp [dotS, normC] | cons a p ih =>
    have h := hh 0 (by simp); simp only [Nat.add_zero] at h
    have ht := ih (n + 1) (fun j hj => by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh (j + 1) (by simpa using hj))
    simp only [dotS, normC]
    calc _ ≤ |a * e n| + |dotS e p (n + 1)| := abs_add_le ..
      _ ≤ |a| * (C * r ^ n) + C * r ^ (n + 1) * normC r p := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ht
      _ = _ := by rw [pow_succ]; ring
theorem global_bound (r : ℝ) (hr : 0 < r) (e : ℕ → ℝ) (p : List ℝ) (hlen : p.length ≤ 100) (hn : normC r p ≤ r ^ 100) (he : ∀ n, e (n + 100) = dotS e p n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |e n| ≤ C * r ^ n := by
  let C := ∑ i ∈ Finset.range 100, |e i| / r ^ i
  refine ⟨C, Finset.sum_nonneg (fun _ _ => by positivity), fun n => ?_⟩
  induction n using Nat.strong_induction_on with | h n ih =>
    by_cases h : n < 100
    · exact (div_le_iff₀ (pow_pos hr n)).mp (Finset.single_le_sum (f := fun i => |e i| / r ^ i) (fun _ _ => by positivity) (Finset.mem_range.mpr h))
    · let t := n - 100; have ht : t + 100 = n := by dsimp [t]; omega
      rw [← ht, he]; exact (dot_bound r C hr.le (Finset.sum_nonneg (fun _ _ => by positivity)) e p t (fun j hj => ih _ (by omega))).trans (by rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by positivity))

def inside (a b : RI) := decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2)
theorem widen {a b : RI} {z : ℝ} (ha : encl a z) (hb : inside a b = true) : encl b z := by
  obtain ⟨hl, hr⟩ := of_decide_eq_true hb; exact ⟨(by exact_mod_cast hl : (b.1 : ℝ) ≤ a.1).trans ha.1, ha.2.trans (by exact_mod_cast hr)⟩
def checkTab (root : RI) : List ℤ → List RI → Bool
  | [], [a] => inside (pt 0) a
  | c :: cs, a :: b :: bs => inside (iadd (pt c) (imul root b)) a && checkTab root cs (b :: bs)
  | _, _ => false
theorem tab_sound {x : ℝ} {r : RI} (hx : encl r x) : ∀ (p : List ℤ) (b : List RI), checkTab r p b = true → List.Forall₂ encl b (heval x p :: qList x p)
  | [], [a], h => .cons (widen (by simpa [heval] using encl_pt 0) h) .nil
  | c :: cs, a :: b :: bs, h => by
    obtain ⟨hh, ht⟩ := (by simpa only [checkTab, Bool.and_eq_true] using h : inside _ _ = true ∧ checkTab _ _ _ = true)
    have ht' := tab_sound hx cs (b :: bs) ht
    apply List.Forall₂.cons _ ht'; apply widen _ hh; simpa [heval] using encl_add (encl_pt (c : ℚ)) (encl_mul hx (by cases ht'; assumption))

def QT : List RI := [((mkRat (-489494513) 500000000000000),(mkRat 449289671 500000000000000)), ((mkRat (-920543971042681) 200000000000000),(mkRat (-4602718414893443) 1000000000000000)), ((mkRat (-614739108024151) 500000000000000),(mkRat (-1229477111150269) 1000000000000000)), ((mkRat (-94315714553623) 100000000000000),(mkRat (-943156297947017) 1000000000000000)), ((mkRat 6180564087645043 1000000000000000),(mkRat 1545141184461887 250000000000000)), ((mkRat 3137736550785859 500000000000000),(mkRat 6275473600354961 1000000000000000)), ((mkRat 489220367626003 500000000000000),(mkRat 978441117878531 1000000000000000)), ((mkRat (-775389120679277) 500000000000000),(mkRat (-1550777947838153) 1000000000000000)), ((mkRat (-2896175938597121) 500000000000000),(mkRat (-5792351652028921) 1000000000000000)), ((mkRat 463205423833601 500000000000000),(mkRat 231602755098997 250000000000000)), ((mkRat 1889573776979381 500000000000000),(mkRat 3779147686462439 1000000000000000)), ((mkRat 341204851492381 250000000000000),(mkRat 1364819507615723 1000000000000000)), ((mkRat (-5857098597374817) 1000000000000000),(mkRat (-1171419703880001) 200000000000000)), ((mkRat (-2432859021716743) 200000000000000),(mkRat (-12164295048767699) 1000000000000000)), ((mkRat (-1182188285844821) 250000000000000),(mkRat (-945750619498647) 200000000000000)), ((mkRat 5473878378990533 500000000000000),(mkRat 2736939198295289 250000000000000)), ((mkRat 16069440036722479 1000000000000000),(mkRat 8034720031862577 500000000000000)), ((mkRat 317501706401423 200000000000000),(mkRat 1587508552721401 1000000000000000)), ((mkRat (-3131765481476163) 200000000000000),(mkRat (-1957353423936311) 125000000000000)), ((mkRat (-121385472385141) 12500000000000),(mkRat (-9710837778621503) 1000000000000000)), ((mkRat 1261590811423617 500000000000000),(mkRat 2523181632198251 1000000000000000)), ((mkRat 1190814076893729 100000000000000),(mkRat 11908140776110631 1000000000000000)), ((mkRat 1463772661785413 1000000000000000),(mkRat 1463772667288223 1000000000000000)), ((mkRat (-361324349409179) 62500000000000),(mkRat (-2890594793162777) 500000000000000)), ((mkRat (-520198514628169) 100000000000000),(mkRat (-1300496285760861) 250000000000000)), ((mkRat 3374565920528813 500000000000000),(mkRat 6749131843541743 1000000000000000)), ((mkRat 9012992263789249 1000000000000000),(mkRat 9012992265694857 1000000000000000)), ((mkRat 3078446026265951 1000000000000000),(mkRat 1539223013863889 500000000000000)), ((mkRat 309856815478631 50000000000000),(mkRat 6197136310694011 1000000000000000)), ((mkRat (-890298385568843) 200000000000000),(mkRat (-2225745963491989) 500000000000000)), ((mkRat (-6310133015755807) 500000000000000),(mkRat (-12620266030851719) 1000000000000000)), ((mkRat (-8914136743209723) 1000000000000000),(mkRat (-1114267092837939) 125000000000000)), ((mkRat (-3769731844779837) 1000000000000000),(mkRat (-942432961097879) 250000000000000)), ((mkRat (-295238288924009) 500000000000000),(mkRat (-59047657755013) 100000000000000)), ((mkRat 118209513069889 10000000000000),(mkRat 5910475653608703 500000000000000)), ((mkRat 5999606998964277 1000000000000000),(mkRat 5999606999139563 1000000000000000)), ((mkRat (-1150830515500797) 500000000000000),(mkRat (-2301661030867131) 1000000000000000)), ((mkRat 1476387160137699 250000000000000),(mkRat 295277432032697 50000000000000)), ((mkRat (-200836901770387) 125000000000000),(mkRat (-803347607041987) 500000000000000)), ((mkRat (-49301111712491) 40000000000000),(mkRat (-1232527792751581) 1000000000000000)), ((mkRat (-597636973739711) 125000000000000),(mkRat (-4781095789871133) 1000000000000000)), ((mkRat (-12873111696976191) 1000000000000000),(mkRat (-1609138962117561) 125000000000000)), ((mkRat 5467177490984853 1000000000000000),(mkRat 5467177491012237 1000000000000000)), ((mkRat 6316149369183123 500000000000000),(mkRat 6316149369193621 500000000000000)), ((mkRat 11224726823601343 1000000000000000),(mkRat 70154542647609 6250000000000)), ((mkRat (-2128967144735967) 1000000000000000),(mkRat (-2128967144723621) 1000000000000000)), ((mkRat (-15441330270853607) 1000000000000000),(mkRat (-15441330270844149) 1000000000000000)), ((mkRat (-1384778890164283) 125000000000000),(mkRat (-5539115560653509) 500000000000000)), ((mkRat (-4662731750314331) 1000000000000000),(mkRat (-4662731750308777) 1000000000000000)), ((mkRat 8697043527066439 1000000000000000),(mkRat 2174260881767673 250000000000000)), ((mkRat 9740154134838931 1000000000000000),(mkRat 1948030826968437 200000000000000)), ((mkRat 258525301681277 50000000000000),(mkRat 40394578387719 7812500000000)), ((mkRat 1950499267519439 250000000000000),(mkRat 7801997070079661 1000000000000000)), ((mkRat (-151891978040493) 1000000000000000),(mkRat (-151891978039033) 1000000000000000)), ((mkRat (-1755149501958619) 250000000000000),(mkRat (-3510299003916681) 500000000000000)), ((mkRat (-2304519780244693) 200000000000000),(mkRat (-576129945061131) 50000000000000)), ((mkRat (-8072094498102679) 1000000000000000),(mkRat (-4036047249051019) 500000000000000)), ((mkRat 1890147066444311 500000000000000),(mkRat 378029413288911 100000000000000)), ((mkRat 8269777625744257 1000000000000000),(mkRat 516861101609039 62500000000000)), ((mkRat 5576790726897061 1000000000000000),(mkRat 2788395363448669 500000000000000)), ((mkRat (-40581529299799) 125000000000000),(mkRat (-324652234398181) 1000000000000000)), ((mkRat (-1275203362843741) 500000000000000),(mkRat (-2550406725687323) 1000000000000000)), ((mkRat (-1956467626638541) 1000000000000000),(mkRat (-1956467626638421) 1000000000000000)), ((mkRat (-1500845153650087) 1000000000000000),(mkRat (-1500845153649997) 1000000000000000)), ((mkRat (-1151328110194747) 1000000000000000),(mkRat (-28783202754867) 25000000000000)), ((mkRat 651033053402319 1000000000000000),(mkRat 651033053402369 1000000000000000)), ((mkRat 1400389965416873 500000000000000),(mkRat 1400389965416891 500000000000000)), ((mkRat 2915653733092021 1000000000000000),(mkRat 583130746618409 200000000000000)), ((mkRat (-4043980979857) 62500000000000),(mkRat (-12940739135539) 200000000000000)), ((mkRat (-48720545190247) 15625000000000),(mkRat (-1559057446087899) 500000000000000)), ((mkRat (-2391967830557323) 1000000000000000),(mkRat (-1195983915278659) 500000000000000)), ((mkRat (-300686303657087) 1000000000000000),(mkRat (-75171575914271) 250000000000000)), ((mkRat 162947158629287 125000000000000),(mkRat 1303577269034297 1000000000000000)), ((mkRat 1 1),(mkRat 1 1)), ((mkRat 0 1),(mkRat 0 1))]
def box : RI := (lb, ub)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem QT_checked : checkTab box coeff73 QT = true := by decide +kernel
theorem q_encl {x : ℝ} (h : encl box x) : List.Forall₂ encl QT.tail (qList x coeff73) := by
  have hh := tab_sound h _ _ QT_checked; cases hh with | cons _ ht => exact ht
def ibDiff (l : List ℤ) (bs : List RI) : List RI := List.zipWith (fun z b => iadd (pt (z : ℚ)) (imul (pt (-3372)) b)) l bs
theorem ib_sound (l : List ℤ) (bs : List RI) (v : List ℝ) (h : List.Forall₂ encl bs v) : List.Forall₂ encl (ibDiff l bs) (diffC (l.map Int.cast) v) := by
  induction h generalizing l with
  | nil => cases l <;> exact .nil
  | cons hb _ ih => cases l with | nil => exact .nil | cons a l =>
    apply List.Forall₂.cons _ (ih l); convert encl_add (encl_pt (a : ℚ)) (encl_mul (encl_pt (-3372)) hb) using 1; (push_cast; ring)
def inorm (r : ℚ) : List RI → ℚ | [] => 0 | a :: l => max (-a.1) a.2 + r * inorm r l
theorem inorm_sound {r : ℚ} (hr : 0 ≤ r) {l : List RI} {v : List ℝ} (h : List.Forall₂ encl l v) : normC r v ≤ (inorm r l : ℚ) := by
  induction h with | nil => simp [normC, inorm] | cons hb _ ih =>
    simp only [inorm, normC, Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_neg]
    exact add_le_add (abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hb.1), hb.2.trans (le_max_right _ _)⟩) (mul_le_mul_of_nonneg_left ih (by exact_mod_cast hr))
def rate : ℚ := 129 / 100
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem norm_ok : inorm rate (ibDiff padded QT.tail) ≤ rate ^ 100 := by decide +kernel
theorem rate_bound {x : ℝ} (h : encl box x) : normC rate (ec x) ≤ (rate : ℝ) ^ 100 :=
  (inorm_sound (r := rate) (by decide +kernel) (ib_sound padded _ _ (q_encl h))).trans (by exact_mod_cast norm_ok)

def ig (r : RI) : List RI → RI | [] => pt 0 | a :: l => iadd a (imul r (ig r l))
def realG (x : ℝ) : List ℝ → ℝ | [] => 0 | a :: l => a + x * realG x l
theorem ig_sound {r : RI} {x : ℝ} (hx : encl r x) {l : List RI} {v : List ℝ} (hv : List.Forall₂ encl l v) : encl (ig r l) (realG x v) := by
  induction hv with | nil => simpa [ig, realG] using encl_pt 0 | cons ha _ ih => exact encl_add ha (encl_mul hx ih)
theorem dot_geom (x : ℝ) (v : List ℝ) (n : ℕ) : dotS (fun n => x ^ n) v n = realG x v * x ^ n := by
  induction v generalizing n with | nil => simp [dotS, realG] | cons _ _ ih => simp only [dotS, realG, ih, pow_succ]; ring
theorem den_box {x : ℝ} (hx : encl box x) : encl (ig box QT.tail) (denomQ x coeff73) := by
  unfold denomQ; rw [← dotQ, dot_geom]; simpa using ig_sound hx (q_encl hx)

def dotI : List ℤ → List ℤ → ℤ | a :: p, b :: q => a * b + dotI p q | _, _ => 0
theorem dotI_range (f : ℕ → ℤ) (v : List ℤ) (n : ℕ) (hf : n = v.length) : dotI ((List.range n).map f) v = ∑ i ∈ Finset.range n, f i * liftV v i := by
  induction v generalizing f n with
  | nil => subst n; simp [dotI]
  | cons _ _ ih => subst n; simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, dotI, Finset.sum_range_succ']; rw [ih _ _ rfl]; simp [liftV, add_comm]
def wd (f : ℕ → ℤ) := (List.range 92).map f
theorem dotI_weight (w : ℕ → ℤ) (v : List ℤ) (hv : v.length = 92) : dotI (wd w) v = weight w (liftV v) := by rw [weight_at, wd, dotI_range _ _ _ hv.symm]

def ws : List (ℕ → ℤ) := [digitsL, digitsD, digitsC 1, digitsC 2, digitsC 3]
def vals (v : List ℤ) := ws.map (fun w => weight w (liftV v))
def ww : List (List ℤ) := [[2, 32, 27, 42, 34, 28, 24, 18, 14, 12, 9, 10, 10, 7, 12, 10, 6, 4, 4, 2, 16, 14, 8, 5, 12, 8, 5, 8, 6, 3, 17, 23, 26, 20, 16, 14, 10, 7, 7, 23, 28, 20, 15, 21, 24, 18, 12, 10, 8, 5, 7, 13, 18, 14, 8, 6, 5, 10, 8, 6, 3, 6, 7, 11, 16, 12, 7, 9, 14, 10, 6, 5, 32, 27, 42, 34, 28, 24, 18, 14, 12, 9, 10, 10, 7, 12, 10, 6, 4, 4, 2, 1], [1, 19, 16, 26, 21, 17, 14, 12, 9, 7, 6, 6, 5, 5, 7, 6, 5, 3, 2, 2, 9, 8, 7, 4, 6, 6, 4, 4, 4, 3, 10, 12, 16, 13, 10, 8, 7, 5, 4, 13, 16, 14, 10, 12, 14, 12, 9, 6, 5, 4, 4, 8, 10, 9, 7, 4, 3, 7, 5, 4, 3, 4, 3, 7, 9, 8, 6, 5, 8, 7, 5, 3, 19, 16, 26, 21, 17, 14, 12, 9, 7, 6, 6, 5, 5, 7, 6, 5, 3, 2, 2, 1], [0, 14, 10, 20, 13, 13, 11, 8, 6, 6, 3, 4, 5, 3, 6, 6, 3, 2, 3, 1, 8, 9, 4, 2, 7, 4, 2, 5, 4, 1, 6, 11, 13, 8, 8, 7, 5, 4, 4, 10, 15, 10, 6, 10, 13, 11, 5, 6, 5, 3, 3, 6, 10, 9, 4, 4, 4, 5, 5, 4, 1, 2, 3, 5, 9, 7, 3, 4, 8, 6, 3, 3, 14, 10, 20, 13, 13, 11, 8, 6, 6, 3, 4, 5, 3, 6, 6, 3, 2, 3, 1, 0], [2, 12, 14, 14, 17, 10, 11, 7, 6, 4, 5, 3, 4, 3, 4, 3, 2, 1, 1, 1, 4, 3, 2, 1, 4, 3, 2, 1, 1, 1, 6, 8, 8, 9, 5, 6, 4, 2, 1, 9, 8, 6, 6, 7, 7, 4, 5, 2, 2, 1, 3, 4, 5, 3, 2, 0, 0, 2, 1, 1, 1, 1, 3, 3, 4, 3, 2, 3, 3, 2, 1, 1, 11, 13, 13, 16, 9, 10, 6, 5, 3, 4, 2, 3, 2, 3, 2, 1, 0, 0, 0, 0], [0, 6, 3, 8, 4, 5, 2, 3, 2, 2, 1, 3, 1, 1, 2, 1, 1, 1, 0, 0, 4, 2, 2, 2, 1, 1, 1, 2, 1, 1, 5, 4, 5, 3, 3, 1, 1, 1, 2, 4, 5, 4, 3, 4, 4, 3, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 1, 3, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 3, 2, 2, 1, 7, 4, 9, 5, 6, 3, 4, 3, 3, 2, 4, 2, 2, 3, 2, 2, 2, 1, 1, 1]]
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem ww_cert : ws.map wd = ww := by decide +kernel
theorem fast_vals (v : List ℤ) (h : v.length = 92) : vals v = ww.map (fun l => dotI l v) := by
  rw [← ww_cert]; simp [vals, List.map_map, Function.comp_def, dotI_weight _ _ h]

def unpack (p z : ℕ) : Nat → List ℤ | 0 => [] | n + 1 => ((z % p : ℕ) : ℤ) :: unpack p (z / p) n
def bv (w z : ℕ) : List ℤ := unpack (2 ^ w) z 92
def cpsData : List (ℕ × ℕ) := [(4, 0x220010100000000000000000955421544111211000100000001000100010061364732218583226351220100100d), (6, 0x40c20c208000100100000000000000100001540e24b21030618510404104204100000100000100000100000104028c0d544c2461076953c8205449189183181082001067), (7, 0x343871214182060810000040010000000060408101016213e6c92638588901818305081008102080810000002000000100000010208f1530e56a4325488c96cd5a0345541d32448890e243030c101f4), (9, 0x883c180b038120704814060201808040000004000103824080301ab1146d2612c746b2a90862260e0582210060180c050201002010080802030000000020000000010481cae4a18ab8f85e2a8e45a24642a0ea60258cd0059238e4501d0d0442209038401f4e), (10, 0x471144460f42b094180580e024070240500c0200c020080206418040100220860d313a8cf2953d3f0bf23c6b154420c4260701604410030060180501006008040040200403000000000204c11408c0279e55e12a354ae1f05e951cf5a911320a85290e31c9120059120390a01d0682a09fd9), (12, 0x21250f40ca0a608406204603d02b02501801600e00900700900500800604c04502c02901e5d047e35b2a22701d83b52b522319813d0fc0bf08f06b05504203102601c01601101000c00c00800900500600200400100200100303c02a2e323b1a258744733c2851e517812a6b85443ec3142541cf3ef2f62401d214a10e0c9091080059048080069b12), (14, 0x203780a9826907ac16104780ca0298084018804600f402b0094018005800e006801203a80bc022006f01750b8336c9f01e2c70815b8a5f200462a128c3b50ad4223066013d03f00bf023c06b015404200c402600700220064019004400c002000900140060008004026c0892064660139cffa310095d1cbc587111c33c4e4cf152de08db1ae05442c6c89b1a6c50c0fc42f7090c1d2052810e032416a04c601b), (15, 0x3227c03d906fd0ac4104c197826903d6058408f00ca014c02100310046007a00ac02a8038055008680c20143022ec1252989c672bd2510c7bf9e232dde47346d48a5f100218a825183b5056a088c0cc013d01f802fc047806b00aa0190025003f005a008800c801900220030004000903f805a0bf912201c06b83919c1b4929803fe8620095d7120ad7d0a5999c27263c5501c18d525f03a98590889d0d3e14301f882f7048611281a25c94), (17, 0x25073482c22143d07b482fb0123406fd02b10104c065e026900f580584023c00ca00530021001e800a903e9817a8093e037c019523004d66852421f9d8e9b859b45731213f8cce84e241e230b77847341b520a5f0400818a8094603b5015a8088c0330013d007e0048c01b200aa0041001900094003f0016800880032001902bf8110c895234c4142fa12f8cc4c4e181e1a8b83846701b4951ae9f468c0ca49a21c480ad7cbb0047aa1b658a9bc408818dd098083a981642089d034f8313412f10b7c), (18, 0x36453630ff503a390b3c0225106950143d03da40bec0246806fd01588041300cbc0269007ac016100ae001f705a101144035040a210254593de4d778ed8b2d924a94d206c4faa43033c93a11c4305731109fc333a09c481e2305bbc11cd036a40a5f02004062a0128c03b500ad40346009c401e7005f801230036400aa00208006400128003f03fc40c0d318d498601d2c580b649950e2172b5c484be198984e18762a969e745624d53528d747d1a43758ce6027ad879a41768847c30db902a6f0811018dd04c04239006ce304e8), (20, 0x2710f0680b7cd0a8a3080c10635404be103a3902cf00225101a540143d00f6900bec0091a006fd0056200413007d2005c104110031910264801d2f01ab748d7937ee92ae1020e2b1e854176342d47522be21aa0d147710faa40c0cf093a10710c057310427f0333a0271201e23016ef011cd00da900a5f0080100970007140059c004330034600271001e70017e00123000d9000aa02e200231123cd51b6d01519e454e6352e428cf31f43f180b6126540e217553474144f322912660c1d8aa169e7309c8255eb1c9b115fb310e3a0ceaa09ef5079a405da2047c3036e4066dc04e7d8b65a), (21, 0x38a0ad6b84283c1e6460ba33847a201b5bc0a8a304060818d50097c203a3901678008944034a80143d007b4802fb002c9c010d105de9823cd40dd5c0543e026a234a12942b887be5c2f82b1603948727e82c88322251341e47604e2d475115f106a83428ee20faa406067824e840e218057310213f80cce804e2401e2300b77806cf40297a00ffb0061a0025c000e280059c00219800d18004e2001e70421e019708ced424f4321e6a2320881333ce75b892d3401153986a5c828cf37af342f26b5218986ef202a9a390513d192226baf2295c70fe160615d6256c40e52d857ecc21c740ceaa04f7a84a10c1c607928a6), (23, 0x297a1f4c7c2ffe7857b690869460ce7a813cf001e64602e8ce047a2006d6f00a8a3010182018d50025f0803a390059e0008944020058030fa043948067ad409f4880f3d401bdec97f194e90f69659fb2249863f9854618879797f8243b3237868055483082c880c88941341e41d81382d4750457c406a8340a3b880faa401819e024e84038860057310084fe0139dc01de7802e1e004646006cf400a5e800ffb0018680025c00038a00059c02fc740496f4954140e513f15f2a6908da8dda65154499209de43208804ccf3875b8958c5768827ecd0f951409181ebcd02f26b4cad9f1371401dda5c2dd02c4662b86bd630a5aea0fe160185758256c40394b60d5a801481948a686), (24, 0x3bcf16976f11531b0fd6970c23ba09515907258c057b690434a30339ea0279e001e646017467011e8800dade00a8a30080c100635400b8dc008d84061a5f04add80396ab02c12c0282466dac455425824089933181e72deb4723356844295434493a2819901ec5c81797f8121d990de1a00aa906082c8806444a04d07903b02702d475022be201aa0d01477100faa400c0cf00e21800acdb00854f0065a2004e77003bcf002e1e002323001b3d0014bd000ffb04506d034e9435dec22953511fb58e6850125008833d65522f167924236a1bb4ca154499802a87624dca4b6abf39d90b2c62bb2209fb4935a3382c822b1332211a7a1964ae1378540ef2ca0b740b08cc5706bd63052d7509a5bc076578d1c9db), (26, 0x2b36c4138840c833442db4ba08c50a01ae7dc05286bc0fd6970308ee809515901c9630057b69010d28c0339ea009e78001e646005d19c011e8800851ec01997b04672f00d83c50297a6007f2fc01d03413cb9033cbba20ba661623bde48848ad3196daf4c4cefb25bdab873d731163550c4429540d124e828199007b17201797f804876640de1a002aa418082c88019112804d07900ec09c02d475008af88028c25007d130017ff300499c400e218002b36c00854f0019688004e77000ef3c002e1e031c83009903726e365c77551a16e3c152d3ffb39c7b00b141e92200c08685012140220c3d65525c81b251bed2b3670fc0a70e84200aa1c624dca34db704a2291d1f1acf85f9270125438038413f0ac8cb4211a7a06592b813785403bcb281bd72a0557d125dcda6), (27, 0x3e8982f16d5448404a083feca0ca94b8136aa401dce8402db4ba046285006b9f700a50d780fd697018477402545640392c60057b69008694600ce7a80301610049e49065b0c009c28440ef5d2816f8bf029de1ee4a32bd5ec89c21a31bc339b4545fb2e5892d1f3a384ba336800f0539a0c8804ae20c4cefb12ded5c1cf5cc42c6aa1844295406892740a066400f62e401797f80243b3203786800554830082c8800c889401d727802d2398045468006a4a600a309400fa260017ff30024ce2003886000566d800854f047f3f806e65ace0a1891589e4b210a3f2d97f6d54da3521fff97c31168504b4ffec738f600b141e9859408eccf21c53a6c069e2764b2e40d9246fb4ad313c0c1d44e7f2ce928e44fd55469de1c0a264ec0f932b817e49c024a870038413f056465a141a7e01edb5e6d55893), (29, 0x2d239887facb034288d417d3a5c09236d00381554415833fe083feca032a52e0136aa400773a1002db4ba0118a14006b9f70029435e00fd69700611dd00254564022b9e200d539c049714e01c2c8700acd974042550501e377ea943c454fd3f1ee6120f272541e5f9145a0f469fe3ce669413527573ab8f1712785c9bb522384ba30da003c0539a0c82012b880c4cefb04b7b5701cf5cc40b1aa86044295401a249d00a0664003d8b9001797f80090ecc8054f8f80209af200c80f0004cb4e801d727800b48e60045468001a929800a3094003e8980017ff3033ef36813eb984a2267383e3269117db1eea73fd094f0e3d9c5c6429e236fe478d97f6d45368d481fff97c606edf7a4fd0b08e2fe182571134621650238ccf21c4dc5a9385487400206a6b68c7434604c6b4601d4fb5a0b3e74b044fd5541a778700a264ec03e4cae03a0f69c16455933bb8e3d), (30, 0x4135e4622a0bd12d3f5b044cbacc0d321bf0287c99907c3cb2c17d3a5c0491b6800e0555102b067fc083feca0195297004daa9000ee742002db4ba008c50a001ae7dc00c889680267b8c06a08cf8145691a03e66a600bf7e6502ba5b49dca201c5b68a25d187d15c35ca7dc0c77efc92642fcad282ffb338cd6fecae4f33c216cc048669413513ab9d5c3c5c49e0b9376a42384ba306d001e014e6832040257100c4cefb025bdab8073d7310163550c044295400d124e803d57ce00bc4d0402418e8006ed0d80153e3e004135e400c80f000265a740075c9e001691cc004546804afa55c0e61ef43a875678b399dab2271b4edc56159a56f30eed0acadb4332b33189cff4251e1c7b385c6429e8b3b6889ab409c451eedd6cfb6cb9030376fbc93f42c24f8af61cf41076b2ecefc548fd5d621b95830454a684c103b358031d0d18098d68c01d4fb5a059f3a5829e97e8080a01778fb5075), (32, 0x2f134111b7af720d975ab60c6acb43098696da074e8a14059b1c60044cbacc034c86fc0287c99901f0f2cb017d3a5c01246da000e0555100ac19ff0083feca00654a5c004daa900090d38a006f182204c8c9c403abb25b02d0ba420228fbe901f820ae5605880941fd646a329f420026d53ea724016fe01b9ee65d3574b17c2901f9751f74fc991821d2951282ffb30e335bfb0ae4f33c085b30120669413504eae75703c5c49e02e4dda902384ba301b40078014e6832010095c400c4cefb0096f6ae00b12eff0087e8840068423c004ffd70003d57ce002f1341002418e8001bb43600153e3e00104d79000c80f0036240bd02986b882a412ef92069e88e18dd76cb51d35b2d3ec4b76f30271ba924effdc01c56159a15bcc3bb10acadb464840ee84d1b870d3b2698182d603ddb22ceda221ab409c4396bb51b2c0ce12a21ca9faa19f5871313ea1a250f46abde0bb8137d08fd5d6206e560c1054a684c040ecd600790a05a05cda923a48b2359)]
def cps : List (List ℤ) := cpsData.map (fun p => bv p.1 p.2)
def orbitF : ℕ → List ℤ → List (List ℤ) | 0, _ => [] | n + 1, v => v :: orbitF n (stepF v)
def buildOrbit : List (List ℤ) → List (List ℤ) | [] => [] | [v] => orbitF 2 v | v :: rest => orbitF 4 v ++ buildOrbit rest
def fullOrbit : List (List ℤ) := buildOrbit cps
def rows0 : List (List ℤ) := [[1182, 770, 596, 366, 220], [1540, 1006, 762, 494, 284], [2012, 1303, 1000, 636, 376], [2606, 1705, 1288, 832, 486], [3410, 2231, 1688, 1095, 627], [4462, 2904, 2222, 1423, 817], [5808, 3793, 2884, 1847, 1077], [7586, 4949, 3754, 2440, 1392], [9898, 6442, 4915, 3154, 1829], [12884, 8387, 6364, 4166, 2354], [16774, 10945, 8300, 5366, 3108], [21890, 14264, 10845, 7025, 4020], [28528, 18579, 14138, 9119, 5271], [37158, 24205, 18372, 11925, 6861], [48410, 31569, 23966, 15495, 8949], [63138, 41175, 31254, 20259, 11625], [82350, 53656, 40821, 26320, 15209], [107312, 69992, 53113, 34409, 19790], [139984, 91188, 69336, 44827, 25821], [182376, 118873, 90273, 58432, 33671], [237746, 155018, 117678, 76193, 43875], [310036, 201983, 153518, 99353, 57165], [403966, 263323, 199990, 129347, 74629], [526646, 343323, 260671, 168789, 97186], [686646, 447405, 340007, 219947, 126692], [894810, 583321, 442943, 286629, 165238], [1166642, 760493, 577508, 373946, 215188], [1520986, 991355, 753198, 487068, 280720], [1982710, 1292152, 981549, 635384, 365777], [2584304, 1684578, 1279278, 827997, 477029], [3369156, 2195851, 1667977, 1079630, 621549], [4391702, 2862243, 2174254, 1406896, 810552], [5724486, 3731430, 2833629, 1834405, 1056452], [7462860, 4863965, 3694922, 2390723, 1377215], [9727930, 6340426, 4815820, 3116889, 1795221], [12680852, 8265442, 6277803, 4062500, 2340549], [16530884, 10774772, 8183863, 5296800, 3050221], [21549544, 14045592, 10669039, 6903398, 3977107], [28091184, 18309581, 13906708, 9000648, 5183828], [36619162, 23868468, 18129293, 11731820, 6758049], [47736936, 31113307, 23633257, 15294780, 8808899], [62226614, 40558683, 30806207, 19936176, 11484231], [81117366, 52872612, 40158060, 25989654, 14969652], [105745224, 68921280, 52352642, 33878726, 19513856], [137842560, 89845799, 68240827, 44162056, 25439677], [179691598, 117120893, 88959717, 57571828, 33160053], [234241786, 152675897, 115967551, 75046243, 43227992], [305351794, 199024985, 151170348, 97830808, 56350638], [398049970, 259445679, 197062717, 127529655, 73457598], [518891358, 338207399, 256889008, 166245780, 95756570], [676414798, 440876375, 334874131, 216712312, 124828355], [881752750, 574720096, 436526087, 282504612, 162722051], [1149440192, 749190052, 569057058, 368261992, 212121142], [1498380104, 976622709, 741802884, 480063032, 276514188], [1953245418, 1273111350, 966992652, 625786818, 360465948], [2546222700, 1659593040, 1260561302, 815782154, 469879244], [3319186080, 2163408127, 1643236390, 1063407055, 612542635], [4326816254, 2820174382, 2142072134, 1386263277, 798480843], [5640348764, 3676315442, 2792379814, 1807079826, 1040889124], [7352630884, 4792357553, 3640072450, 2355682460, 1356875974], [9584715106, 6247206010, 4745111242, 3070805045, 1768798819], [12494412020, 8143731312, 6185610745, 4003042115, 2305759160], [16287462624, 10615951838, 8063462631, 5218262473, 3005737520], [21231903676, 13838734006, 10511273604, 6802411151, 3918218921], [27677468012, 18039866103, 13702309311, 8867467178, 5107691523], [36079732206, 23516328594, 17862036048, 11559433288, 6658262870], [47032657188, 30655383250, 23284478803, 15068584916, 8679593469], [61310766500, 39961658023, 30353168325, 19643125285, 11314472890], [79923316046, 52093099573, 39567723260, 25606275696, 14749317090], [104186199146, 67907386550, 51579530146, 33379784410, 19226884590], [135814773100, 88522531534, 67237912802, 43513168749, 25063691549], [177045063068, 115395972478, 87649867697, 56722683014, 32672512357], [230791944956, 150427476813, 114258332578, 73942536280, 42591076098], [300854953626, 196093970932, 148944459080, 96389613059, 55520881487]]

def chkPairs : List (List ℤ) → Bool | v :: w :: t => (Nat.repeat stepF 4 v == w) && chkPairs (w :: t) | _ => true
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem step_cps_ok : chkPairs cps = true := by decide +kernel
theorem cps_len_ok : cps.all (fun v => v.length == 92) = true := by decide +kernel
theorem start_ok : cps[0]! = startV := by decide +kernel
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem rows_ok : fullOrbit.map (fun v => ww.map (fun l => dotI l v)) = rows0 := by decide +kernel
theorem fullOrbit_len : fullOrbit.length = 74 := by decide +kernel

def vlinear (c : ℤ) : List ℤ → List ℤ → List ℤ
  | [], ys => ys | x :: xs, [] => c * x :: vlinear c xs [] | x :: xs, y :: ys => (c * x + y) :: vlinear c xs ys
theorem lift_linear (c : ℤ) (xs ys : List ℤ) : liftV (vlinear c xs ys) = c • liftV xs + liftV ys := by
  induction xs generalizing ys with | nil => funext i; simp [vlinear, liftV] | cons _ _ ih => funext i; cases ys with
    | nil => cases i with | zero => simp [vlinear, liftV] | succ i => simpa [vlinear, liftV] using congrFun (ih []) i
    | cons _ _ => cases i with | zero => simp [vlinear, liftV] | succ i => simpa [vlinear, liftV] using congrFun (ih _) i
def lsComb : List ℤ → List (List ℤ) → List ℤ | c :: cs, v :: vs => vlinear c v (lsComb cs vs) | _, _ => []
def follows : List (List ℤ) → List ℤ → Prop | [], _ => True | r :: rs, v => r = v ∧ follows rs (stepV r)

theorem follows_stepF : ∀ n v, v.length = 92 → follows (orbitF n v) v ∧ (orbitF n v).all (fun u => u.length == 92) = true
  | 0, _, _ => ⟨trivial, rfl⟩
  | n + 1, v, hv =>
    let ih := follows_stepF n (stepF v) (stepF_len v hv)
    ⟨⟨rfl, by rw [← stepF_eq v hv]; exact ih.1⟩, by simp [orbitF, hv, ih.2]⟩

theorem orbitF_len : ∀ n v, (orbitF n v).length = n | 0, _ => rfl | n + 1, v => by simp [orbitF, orbitF_len n]

theorem repeat_stepV_succ (k : ℕ) (v : List ℤ) : stepV (Nat.repeat stepV k v) = Nat.repeat stepV k (stepV v) := by
  induction k with | zero => rfl | succ k ih => dsimp [Nat.repeat]; rw [ih]

theorem follows_append : ∀ xs ys v, follows xs v → follows ys (Nat.repeat stepV xs.length v) → follows (xs ++ ys) v
  | [], ys, _, _, hy => hy
  | _ :: xs, ys, v, ⟨rfl, hx⟩, hy => ⟨rfl, follows_append xs ys (stepV v) hx (by rw [List.length_cons, Nat.repeat, repeat_stepV_succ] at hy; exact hy)⟩

theorem build_ok : ∀ ls : List (List ℤ), ls.all (fun v => v.length == 92) = true → chkPairs ls = true →
    follows (buildOrbit ls) (ls[0]!) ∧ (buildOrbit ls).all (fun u => u.length == 92) = true
  | [], _, _ => ⟨trivial, rfl⟩
  | [v], hl, _ => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at hl
    exact follows_stepF 2 v hl
  | v :: w :: t, hl, hc => by
    simp only [chkPairs, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl hc
    have h1 := follows_stepF 4 v hl.1
    have h2 := build_ok (w :: t) (by simp [hl.2]) hc.2
    refine ⟨follows_append (orbitF 4 v) (buildOrbit (w :: t)) v h1.1 ?_, by simp [buildOrbit, h1.2, h2.2]⟩
    rw [orbitF_len, ← repeat_stepF 4 v hl.1, hc.1]; exact h2.1

theorem fullOrbit_ok : follows fullOrbit startV ∧ fullOrbit.all (fun u => u.length == 92) = true := by
  have h := build_ok cps cps_len_ok step_cps_ok
  rwa [start_ok] at h

theorem comb_obs (g : Vect →ₗ[ℤ] ℤ) (p : List ℤ) (vs : List (List ℤ)) (v : List ℤ) (h : follows vs v) (hl : p.length = vs.length) (n : ℕ) :
    obs g (lsComb p vs) n = scEval (obs g v) p n := by
  induction p generalizing vs v n with
  | nil => obtain rfl : vs = [] := (by simpa using hl.symm); have he : liftV [] = 0 := (by funext i; simp [liftV]); simp [lsComb, obs, he, scEval]
  | cons c p ih => cases vs with | nil => simp at hl | cons b vs =>
    obtain ⟨rfl, ht⟩ := h; have hh := ih vs (stepV b) ht (by simpa using hl) n
    rw [lsComb, obs, lift_linear, map_add, map_smul, map_add, map_smul, smul_eq_mul, scEval]; change _ + obs g (lsComb p vs) n = _; rw [hh]
    have hshift : ∀ k, obs g (stepV b) k = obs g b (k + 1) := by intro k; simp [obs, lift_step, pow_succ, Module.End.mul_apply]
    suffices hh' : ∀ k, scEval (obs g (stepV b)) p k = scEval (obs g b) p (k + 1) by rw [hh']; rfl
    clear ih ht hh hl; induction p with | nil => simp [scEval] | cons _ _ ih => intro k; simp [scEval, hshift, ih]

set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem cancel_all : lsComb coeff73 fullOrbit = List.replicate 92 (0 : ℤ) := by decide +kernel
theorem scalar_recurrence (g : Vect →ₗ[ℤ] ℤ) (n : ℕ) : scEval (obs g startV) coeff73 n = 0 := by
  rw [← comb_obs g coeff73 fullOrbit startV fullOrbit_ok.1 (by simp [fullOrbit_len]; decide) n, cancel_all, obs]
  have hz : liftV (List.replicate 92 (0 : ℤ)) = 0 := by funext i; change ((List.replicate 92 (0 : ℤ))[i]?).getD 0 = 0; rw [List.getElem?_replicate]; split <;> rfl
  rw [hz, map_zero, map_zero]

def traceOK : List (List ℤ) → Vect → Prop | [], _ => True | r :: rs, v => ws.map (fun w => weight w v) = r ∧ traceOK rs (trans v)
theorem trace_of_follows : ∀ (rs : List (List ℤ)) (v : List ℤ),
    rs.all (fun u => u.length == 92) = true → follows rs v → traceOK (rs.map (fun u => ww.map (fun l => dotI l u))) (liftV v)
  | [], _, _, _ => trivial
  | r :: rs, v, hl, h => by
    obtain ⟨rfl, ht⟩ := h
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
    exact ⟨by simpa [vals] using fast_vals r hl.1, lift_step r ▸ trace_of_follows rs (stepV r) hl.2 ht⟩
theorem trace0 : traceOK rows0 (liftV startV) := by
  rw [← rows_ok]; exact trace_of_follows fullOrbit startV fullOrbit_ok.2 fullOrbit_ok.1

theorem conv (x : ℝ) (hx : encl box x) (hp : heval x coeff73 = 0) (hd : denomQ x coeff73 ≠ 0) (h : ℕ → ℝ) (hh : ∀ n, evalS h coeff73 n = 0) :
    Filter.Tendsto (fun n => h n / x ^ n) Filter.atTop (nhds (amplitude x coeff73 h)) := by
  have hr : (0 : ℝ) < rate := by norm_num [rate]
  have hxr : (rate : ℝ) < x := lt_of_lt_of_le (by norm_num [box, lb, rate] : (rate : ℝ) < (box.1 : ℝ)) hx.1
  have hxp := hr.trans hxr; obtain ⟨h1, h2⟩ := residual_laws x coeff73 h hp hd hh
  have hl : (ec x).length ≤ 100 := by simp only [ec, diffC, List.length_zipWith, List.length_map, q_len]; decide +kernel
  obtain ⟨C, hC, hb⟩ := global_bound rate hr _ _ hl (rate_bound hx) (ec_rule x _ h1 h2)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hxp.le) ((div_lt_one hxp).mpr hxr)
  apply Metric.tendsto_atTop.mpr; intro ε hε
  have ht' : Filter.Tendsto (fun n : ℕ => C * ((rate : ℝ) / x) ^ n) Filter.atTop (nhds 0) := by simpa using ht.const_mul C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht'.eventually_lt_const hε)
  refine ⟨N, fun n hn => ?_⟩; rw [Real.dist_eq, show h n / x ^ n - amplitude x coeff73 h = residual x coeff73 h n / x ^ n by unfold residual; field_simp, abs_div, abs_of_pos (pow_pos hxp n)]
  exact (div_le_div_of_nonneg_right (hb n) (pow_pos hxp n).le).trans_lt (by simpa [div_pow, mul_div_assoc] using hN n hn)

def entry (r : List ℤ) (j : ℕ) : ℤ := r[j]?.getD 0
def isum (j : ℕ) : List RI → List (List ℤ) → RI | a :: l, r :: rs => iadd (imul a (pt (entry r j))) (isum j l rs) | _, _ => pt 0
def moving (w : ℕ → ℤ) (v : Vect) (n : ℕ) : ℝ := weight w ((trans ^ n) v)
theorem dot_shift (w : ℕ → ℤ) (v : Vect) (l : List ℝ) (n : ℕ) : dotS (moving w (trans v)) l n = dotS (moving w v) l (n + 1) := by
  induction l generalizing n with | nil => rfl | cons _ _ ih => rw [dotS, dotS, ih]; simp [moving, pow_succ, Module.End.mul_apply]
theorem project_samples {j : ℕ} {w : ℕ → ℤ} (hw : ws[j]? = some w) {l : List RI} {p : List ℝ} (hl : List.Forall₂ encl l p) (rs : List (List ℤ)) (v : Vect) (ht : traceOK rs v) (hn : rs.length = l.length) :
    encl (isum j l rs) (dotS (moving w v) p 0) := by
  induction hl generalizing rs v with
  | nil => cases rs <;> simpa [isum, dotS] using encl_pt 0
  | @cons a b l p ha _ ih => cases rs with | nil => simp at hn | cons r rs =>
    obtain ⟨he, hh⟩ := ht; have hv : entry r j = weight w v := by rw [entry, ← he, List.getElem?_map, hw]; rfl
    have hs : dotS (moving w (trans v)) p 0 = dotS (moving w v) p 1 := dot_shift w v p 0
    rw [isum, dotS, ← hs]; apply encl_add _ (ih rs _ hh (by simpa using hn))
    simpa [moving, hv] using encl_mul ha (encl_pt (entry r j : ℚ))

def dbox : RI := (96337436, 96337437)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem d_ok : inside (ig box QT.tail) dbox = true := by decide +kernel
theorem d_encl {x : ℝ} (hx : encl box x) : encl dbox (denomQ x coeff73) := widen (den_box hx) d_ok
def invD : RI := (1 / dbox.2, 1 / dbox.1)
theorem inv_sound {x : ℝ} (hx : encl box x) : encl invD (denomQ x coeff73)⁻¹ := by
  obtain ⟨h1, h2⟩ := d_encl hx; have hp : (0 : ℝ) < (dbox.1 : ℝ) := by norm_num [dbox]
  simpa [encl, invD, one_div] using And.intro (inv_anti₀ (hp.trans_le h1) h2) (inv_anti₀ hp h1)
abbrev signal (w : ℕ → ℤ) := moving w (liftV startV)
noncomputable abbrev A (x : ℝ) (w : ℕ → ℤ) := amplitude x coeff73 (signal w)
theorem A_box {x : ℝ} (hx : encl box x) {j : ℕ} {w : ℕ → ℤ} (hj : ws[j]? = some w) : encl (imul (isum j QT.tail rows0) invD) (A x w) := by
  have H := project_samples hj (q_encl hx) rows0 _ trace0 (by decide +kernel); rw [dotQ] at H
  simpa [A, amplitude, signal, div_eq_mul_inv] using encl_mul H (inv_sound hx)
def ab0 : RI := (1184056 / 1000, 1184057 / 1000)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem ac0 : inside (imul (isum 0 QT.tail rows0) invD) ab0 = true := by decide +kernel
theorem amplitude0 {x : ℝ} (hx : encl box x) : encl ab0 (A x digitsL) := widen (A_box hx (j := 0) rfl) ac0
def ab1 : RI := (771754 / 1000, 771755 / 1000)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem ac1 : inside (imul (isum 1 QT.tail rows0) invD) ab1 = true := by decide +kernel
theorem amplitude1 {x : ℝ} (hx : encl box x) : encl ab1 (A x digitsD) := widen (A_box hx (j := 1) rfl) ac1
def ab2 : RI := (586191 / 1000, 586192 / 1000)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem ac2 : inside (imul (isum 2 QT.tail rows0) invD) ab2 = true := by decide +kernel
theorem amplitude2 {x : ℝ} (hx : encl box x) : encl ab2 (A x (digitsC 1)) := widen (A_box hx (j := 2) rfl) ac2
def ab3 : RI := (379354 / 1000, 379356 / 1000)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem ac3 : inside (imul (isum 3 QT.tail rows0) invD) ab3 = true := by decide +kernel
theorem amplitude3 {x : ℝ} (hx : encl box x) : encl ab3 (A x (digitsC 2)) := widen (A_box hx (j := 3) rfl) ac3
def ab4 : RI := (218509 / 1000, 218510 / 1000)
set_option maxRecDepth 8192 in set_option maxHeartbeats 3000000 in
theorem ac4 : inside (imul (isum 4 QT.tail rows0) invD) ab4 = true := by decide +kernel
theorem amplitude4 {x : ℝ} (hx : encl box x) : encl ab4 (A x (digitsC 3)) := widen (A_box hx (j := 4) rfl) ac4

noncomputable abbrev K (x : ℝ) := A x digitsD / x ^ 25
noncomputable abbrev Lval (x : ℝ) := (A x (digitsC 2) + A x (digitsC 3) - A x (digitsC 1)) / (A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3))
theorem xpos {x : ℝ} (hx : encl box x) : 1 < x := lt_of_lt_of_le (by norm_num [box, lb] : (1 : ℝ) < (box.1 : ℝ)) hx.1
theorem sigconv {x : ℝ} (hx : encl box x) (hp : heval x coeff73 = 0) (w : ℕ → ℤ) : Tendsto (fun n => signal w n / x ^ n) atTop (𝓝 (A x w)) := by
  apply conv x hx hp (ne_of_gt (lt_of_lt_of_le (by norm_num [dbox] : (0 : ℝ) < (dbox.1 : ℝ)) (d_encl hx).1))
  intro n; change evalS (fun i => (obs (weight w) startV i : ℝ)) coeff73 n = 0; rw [cast_evalS, scalar_recurrence]; norm_num
theorem bounds_final {x : ℝ} (hx : encl box x) : 1.021 ≤ K x ∧ K x < 1.022 ∧ 0.005 ≤ Lval x ∧ Lval x < 0.015 := by
  have hD := amplitude1 hx; have h1 := amplitude2 hx; have h2 := amplitude3 hx; have h3 := amplitude4 hx
  norm_num [encl, ab1, ab2, ab3, ab4] at hD h1 h2 h3
  have hxp : 0 < x := (xpos hx).le.trans_lt' zero_lt_one
  have lo : (755821 / 1000 : ℝ) ≤ x ^ 25 := by
    apply le_trans _ (pow_le_pow_left₀ (a := (box.1 : ℝ)) (by norm_num [box, lb]) hx.1 25)
    change (755821 / 1000 : ℝ) ≤ (box.1 : ℝ) ^ 25; norm_num [box, lb, ub]
  have hi : x ^ 25 ≤ (755823 / 1000 : ℝ) := by
    apply le_trans (pow_le_pow_left₀ hxp.le hx.2 25) _
    change (box.2 : ℝ) ^ 25 ≤ (755823 / 1000 : ℝ); norm_num [box, lb, ub]
  have hS : 0 < A x (digitsC 1) + A x (digitsC 2) + A x (digitsC 3) := by linarith
  unfold K Lval; rw [le_div_iff₀ (pow_pos hxp 25), div_lt_iff₀ (pow_pos hxp 25), le_div_iff₀ hS, div_lt_iff₀ hS]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem solved :
    ∃ lam k L : ℝ,
      Filter.Tendsto (fun n : ℕ => (len (a (n + 1)) : ℝ) / (len (a n) : ℝ)) Filter.atTop (nhds lam) ∧
      (1.021 : ℝ) ≤ k ∧ k < (1.022 : ℝ) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (DC (a n) : ℝ)) (fun n : ℕ => k * lam ^ n) ∧
      Filter.Tendsto
        (fun n : ℕ => ((c 2 (a n) : ℝ) + (c 3 (a n) : ℝ) - (c 1 (a n) : ℝ)) / ((c 1 (a n) : ℝ) + (c 2 (a n) : ℝ) + (c 3 (a n) : ℝ)))
        Filter.atTop (nhds L) ∧
      (0.005 : ℝ) ≤ L ∧ L < (0.015 : ℝ) := by
  obtain ⟨x, hx, hp⟩ := root_exists; have hb : encl box x := hx; have hx1 := xpos hb; have hx0 : 0 < x := by linarith
  obtain ⟨hk, hk', hL, hL'⟩ := bounds_final hb
  have hl0 : A x digitsL ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab0] : (0 : ℝ) < (ab0.1 : ℝ)) (amplitude0 hb).1)
  have hd0 : A x digitsD ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num [ab1] : (0 : ℝ) < (ab1.1 : ℝ)) (amplitude1 hb).1)
  have hlen (n : ℕ) : signal digitsL n = (len (a (n + 25)) : ℝ) := by change (obs (weight digitsL) startV n : ℝ) = _; rw [len_obs, Nat.add_comm 25 n]; norm_cast
  have hdc (n : ℕ) : signal digitsD n = (DC (a (n + 25)) : ℝ) + 1 := by change (obs (weight digitsD) startV n : ℝ) = _; rw [dc_obs, Nat.add_comm 25 n]; norm_cast
  have hc (d n : ℕ) : signal (digitsC d) n = (c d (a (n + 25)) : ℝ) := by change (obs (weight (digitsC d)) startV n : ℝ) = _; rw [c_obs, Nat.add_comm 25 n]; norm_cast
  refine ⟨x, K x, Lval x, ?_, hk, hk', ?_, ?_, hL, hL'⟩
  · apply (tendsto_add_atTop_iff_nat 25).mp; have h := sigconv hb hp digitsL
    have H := (((tendsto_add_atTop_iff_nat 1).mpr h).div h hl0).mul_const x; rw [div_self hl0, one_mul] at H
    apply H.congr; intro n; simp only [Pi.div_apply, hlen, Nat.add_right_comm n 1 25, pow_succ]; field_simp
  · apply Asymptotics.isEquivalent_of_tendsto_one; apply (tendsto_add_atTop_iff_nat 25).mp
    have H := ((sigconv hb hp digitsD).sub (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hx0.le) (inv_lt_one_of_one_lt₀ hx1))).div_const (A x digitsD)
    rw [sub_zero, div_self hd0] at H; apply H.congr; intro n; simp only [Pi.div_apply, hdc, K, pow_add, inv_pow]; field_simp; ring
  · apply (tendsto_add_atTop_iff_nat 25).mp
    have h1 := sigconv hb hp (digitsC 1); have h2 := sigconv hb hp (digitsC 2); have h3 := sigconv hb hp (digitsC 3)
    have ha := (amplitude2 hb).1; have hbb := (amplitude3 hb).1; have hcc := (amplitude4 hb).1; norm_num [ab2, ab3, ab4] at ha hbb hcc
    have H := ((h2.add h3).sub h1).div ((h1.add h2).add h3) (by linarith)
    apply H.congr; intro n; simp only [Pi.div_apply, hc, ← add_div, ← sub_div]; field_simp

end OMA.S_oeis_a005150

theorem OMA.solution : type_of% @OMA.S_oeis_a005150.main := OMA.S_oeis_a005150.solved
