module

public import W1Infinity.Yangian.ScalarExtension.Specialization

/-!
# Ordered words of the two scalar charts

The strip from 0 to 2n is obtained by repeatedly bracketing the horizontal mode with the mode at (1,2). Beyond the strip
use the vertical mode at (0,1). Reflection of this outer part gives the negative indices. The remaining central mode is
recorded separately. All these operations commute with specialization.

These are the modified generators of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, §6.1 and §7.2, at matrix rank
one. See (6.14) and Definition 6.1.3.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

/-- A word sorted in a specified order, allowing repetitions. -/
abbrev OrderedWord {I : Type} (r : I → I → Prop) := {l : List I // l.Pairwise r}

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  (s p : R)

local notation "Y" => AffineYangian s p
local notation "t" => m2Mode s p

/-- Raising along the strip of the first chart. -/
def stripMode (n : ℕ) : ℕ → Y
  | 0 => t n 0
  | m+1 => -(algebraMap ℚ R (((2*n-m : ℕ) : ℚ)⁻¹)) •
      (t 1 2 * stripMode n m - stripMode n m * t 1 2)

/-- The nonnegative modes, continuing the strip by lowering in the first index. -/
def chartMode (n m : ℕ) : Y :=
  if m ≤ 2*n then stripMode s p n m else
    algebraMap ℚ R (((n+1 : ℕ) : ℚ)⁻¹) •
      (chartMode (n+1) m * t 0 1 - t 0 1 * chartMode (n+1) m)
termination_by m-2*n
decreasing_by omega

/-- A signed mode. Indices below zero use the reflected chart. -/
def loopMode : ℕ × ℤ → Y
  | (n, .ofNat m) => chartMode s p n m
  | (n, .negSucc m) => (-1 : R)^n • flip s p (chartMode s p n (2*n+(m+1)))

/-- A central power and an ordered monomial in the signed modes. -/
def loopWord {r : ℕ × ℤ → ℕ × ℤ → Prop} (i : ℕ × OrderedWord r) : Y :=
  (-psi s p 0)^i.1 * (i.2.val.map (loopMode s p)).prod

/-- An ordered monomial in the original M2 generators. -/
def m2Word {r : ℕ × ℕ → ℕ × ℕ → Prop} (i : OrderedWord r) : M2 s p :=
  (i.val.map (fun k => M2.t s p k.1 k.2)).prod

variable {s p} (u : R →+* S) {s' p' : S} (h : u s = s') (k : u p = p')

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- Reflection commutes with change of parameters. -/
theorem specialize_flip (x : Y) :
    specialize u h k (flip s p x) = flip s' p' (specialize u h k x) := by
  induction x using AffineYangian.induction <;>
    simp_all only [specialize_scalar, AlgEquiv.commutes, flip_e, flip_f, flip_psi, specialize_smul,
      specialize_e, specialize_f, specialize_psi, map_neg, map_one, map_pow, map_add, map_mul]

/-- The modes in the origin chart specialize over arbitrary `ℚ`-algebras. -/
theorem specialize_chartMode (n m : ℕ) :
    specialize u h k (chartMode s p n m) = chartMode s' p' n m := by
  induction d : m-2*n using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    conv_rhs => rw [chartMode]
    rw [chartMode]
    split
    · clear ih d
      induction m with
      | zero => exact specialize_m2Mode u h k n 0
      | succ m ind =>
        simp only [stripMode, specialize_smul, map_neg, map_ratAlgebraMap, map_sub, map_mul,
          specialize_m2Mode, ind (by omega)]
    · simp only [specialize_smul, map_ratAlgebraMap, map_sub, map_mul, specialize_m2Mode,
        ih (m-2*(n+1)) (by omega) (n+1) rfl]

/-- The signed modes specialize with the same indices. -/
theorem specialize_loopMode (i : ℕ × ℤ) :
    specialize u h k (loopMode s p i) = loopMode s' p' i := by
  rcases i with ⟨n, m | m⟩ <;>
    simp only [loopMode, specialize_smul, map_pow, map_neg, map_one, specialize_flip, specialize_chartMode]

/-- Every ordered word specializes with its order unchanged. -/
theorem specialize_loopWord {r : ℕ × ℤ → ℕ × ℤ → Prop} (i : ℕ × OrderedWord r) :
    specialize u h k (loopWord s p i) = loopWord s' p' i := by
  simp only [loopWord, map_mul, map_pow, map_neg, specialize_psi, map_list_prod, List.map_map,
    Function.comp_def, specialize_loopMode]

/-- Every ordered M2 word specializes with its order unchanged. -/
theorem specialize_m2Word {r : ℕ × ℕ → ℕ × ℕ → Prop} (i : OrderedWord r) :
    M2.specialize u h k (m2Word s p i) = m2Word s' p' i := by
  simp only [m2Word, map_list_prod, List.map_map, Function.comp_def, M2.specialize_t]

end W1Infinity.Yangian.Shifted
