
import Dedekind.EtaPositiveMultiplier50
import Dedekind.LowerShear
import Dedekind.PaperI_ExactLogRademacher57B

set_option maxHeartbeats 3000000

namespace FinalProof.Test79A

/-- Positive exponents of one parabolic block. -/
structure Block where
  x : ℕ
  y : ℕ
  hx : 0 < x
  hy : 0 < y

/-- Entries of a natural-number matrix. -/
structure Entries where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def PositiveDet (M : Entries) : Prop :=
  0 < M.a ∧
  0 < M.b ∧
  0 < M.c ∧
  0 < M.d ∧
  M.a * M.d = M.b * M.c + 1

def phi (M : Entries) : ℚ :=
  phiPositive M.a M.b M.c M.d

/-- Entries of U^(p*x) L^(q*y). -/
def single (p q : ℕ) (B : Block) : Entries :=
  ⟨1 + (p * B.x) * (q * B.y),
    p * B.x,
    q * B.y,
    1⟩

/-- Left multiplication by U^(p*x) L^(q*y). -/
def prepend (p q : ℕ)
    (B : Block) (M : Entries) : Entries :=
  let x := p * B.x
  let y := q * B.y
  ⟨M.a + x * (M.c + y * M.a),
    M.b + x * (M.d + y * M.b),
    M.c + y * M.a,
    M.d + y * M.b⟩

/-- Every nonempty word, without a length bound. -/
def word (p q : ℕ) (last : Block) :
    List Block → Entries
  | [] => single p q last
  | B :: tail => prepend p q B (word p q last tail)

def weight (p q : ℕ) (B : Block) : ℚ :=
  ((p * B.x : ℕ) : ℚ) -
  ((q * B.y : ℕ) : ℚ)

def total (p q : ℕ) (last : Block)
    (rest : List Block) : ℚ :=
  weight p q last + (rest.map (weight p q)).sum

/-- Base block is strictly positive and unimodular. -/
theorem single_positive
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (B : Block) :
    PositiveDet (single p q B) := by
  have hx := B.hx
  have hy := B.hy
  unfold PositiveDet single
  dsimp
  refine ⟨by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  ring

/-- Certified lower shear followed by upper shear. -/
theorem prepend_positive
    (p q : ℕ) (B : Block) (M : Entries)
    (hM : PositiveDet M) :
    PositiveDet (prepend p q B M) := by
  rcases M with ⟨a,b,c,d⟩
  rcases hM with ⟨ha,hb,hc,hd,hdet⟩
  unfold PositiveDet prepend
  dsimp at *
  refine ⟨by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  calc
    (a + p * B.x * (c + q * B.y * a)) *
        (d + q * B.y * b)
      =
        (b + p * B.x * (d + q * B.y * b)) *
        (c + q * B.y * a) +
        (a * d - b * c) := by
          have hle : b * c ≤ a * d := by omega
          have hsub : a * d - b * c = 1 := by omega
          rw [hsub]
          nlinarith [hdet]
    _ = _ := by
      have hsub : a * d - b * c = 1 := by omega
      rw [hsub]

/-- Exact base phase, using the certified L-power identity. -/
theorem single_phase
    (p q : ℕ) (hq : 0 < q) (B : Block) :
    phi (single p q B) = 3 + weight p q B := by
  have hy : 0 < q * B.y :=
    Nat.mul_pos hq B.hy
  have hL :=
    phi_L_pow_50 (q * B.y) hy
  have hU :=
    phi_left_shear_18
      1 0 (q * B.y) 1 (p * B.x) hy
  unfold phi single weight
  dsimp
  simp only [zero_add, mul_one] at hU
  rw [hU, hL]
  ring

/-- Exact phase change under prepending a positive block. -/
theorem prepend_phase
    (p q : ℕ) (B : Block) (M : Entries)
    (hM : PositiveDet M) :
    phi (prepend p q B M) =
      phi M + weight p q B := by
  rcases M with ⟨a,b,c,d⟩
  rcases hM with ⟨ha,hb,hc,hd,hdet⟩
  dsimp at *
  have hL :=
    phi_left_lower_shear_19
      a b c d (q * B.y) hb hc hd hdet
  have hnewc : 0 < c + q * B.y * a := by
    positivity
  have hU :=
    phi_left_shear_18
      a b
      (c + q * B.y * a)
      (d + q * B.y * b)
      (p * B.x) hnewc
  unfold phi prepend weight
  dsimp
  rw [hU, hL]
  ring

/-- Arbitrary-length positive-word phase identity. -/
theorem word_positive_phase
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (last : Block) (rest : List Block) :
    PositiveDet (word p q last rest) ∧
    phi (word p q last rest) =
      3 + total p q last rest := by
  induction rest with
  | nil =>
      constructor
      · exact single_positive p q hp hq last
      · simpa [word, total] using
          single_phase p q hq last
  | cons B tail ih =>
      rcases ih with ⟨hpos,hphase⟩
      constructor
      · exact prepend_positive p q B
          (word p q last tail) hpos
      · change
          phi (prepend p q B (word p q last tail)) =
            3 + total p q last (B :: tail)
        rw [prepend_phase p q B
          (word p q last tail) hpos, hphase]
        simp only [total, List.map_cons, List.sum_cons]
        ring

/-- Rescaling changes upper exponents by N and lower
    exponents by 1/N, exactly as in the manuscript. -/
theorem rescale_word
    (N : ℕ) (last : Block) (rest : List Block) :
    let G := word 1 N last rest
    let K := word N 1 last rest
    K.a = G.a ∧
    K.b = N * G.b ∧
    G.c = N * K.c ∧
    K.d = G.d := by
  induction rest with
  | nil =>
      simp [word, single]; ring
  | cons B tail ih =>
      dsimp only at ih
      rcases ih with ⟨ha,hb,hc,hd⟩
      simp only [word, prepend, one_mul]
      rw [ha, hb, hc, hd]
      constructor
      · ring
      constructor
      · ring
      constructor <;> ring

def exponentSum (last : Block)
    (rest : List Block) : ℕ :=
  last.x + last.y +
    (rest.map (fun B => B.x + B.y)).sum

theorem total_difference
    (N : ℕ) (last : Block) (rest : List Block) :
    total N 1 last rest - total 1 N last rest =
      ((N : ℚ) - 1) * (exponentSum last rest : ℚ) := by
  induction rest with
  | nil =>
      simp [total, weight, exponentSum]; ring
  | cons B tail ih =>
      simp only [total, List.map_cons,
        List.sum_cons, weight, one_mul] at ih ⊢
      simp only [exponentSum, List.map_cons,
        List.sum_cons] at ih ⊢
      push_cast at ih ⊢
      linear_combination ih

/-- Proposition A.1, universal phase component. -/
theorem paperI_A1_phase
    (N : ℕ) (hN : 0 < N)
    (last : Block) (rest : List Block) :
    phi (word N 1 last rest) -
      phi (word 1 N last rest) =
      ((N : ℚ) - 1) * (exponentSum last rest : ℚ) := by
  rw [(word_positive_phase N 1 hN
      (by omega) last rest).2,
      (word_positive_phase 1 N
      (by omega) hN last rest).2]
  calc
    _ = total N 1 last rest - total 1 N last rest := by
      ring
    _ = _ := total_difference N last rest

/-- Under N ≡ 1 mod 48, the phase is an integer
    multiple of 48. -/
theorem paperI_A1_phase_multiple_48
    (N : ℕ) (hN : 0 < N)
    (h48 : N % 48 = 1)
    (last : Block) (rest : List Block) :
    ∃ k : ℕ,
      phi (word N 1 last rest) -
        phi (word 1 N last rest) =
          48 * (k : ℚ) := by
  refine ⟨(N / 48) * exponentSum last rest, ?_⟩
  rw [paperI_A1_phase N hN last rest]
  have he : N = 48 * (N / 48) + 1 := by
    omega
  have heq : (N : ℚ) =
      48 * ((N / 48 : ℕ) : ℚ) + 1 := by
    exact_mod_cast he
  push_cast
  rw [heq]
  ring

#print axioms word_positive_phase
#print axioms rescale_word
#print axioms paperI_A1_phase
#print axioms paperI_A1_phase_multiple_48

end FinalProof.Test79A
