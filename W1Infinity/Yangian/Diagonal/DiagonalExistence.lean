module

public import W1Infinity.Yangian.Diagonal.DiagonalAction
public import W1Infinity.Yangian.Diagonal.Diagonal
import W1Infinity.Yangian.Diagonal.DiagonalSequences

/-!
# Arbitrary highest weights in the original M2 generators

At level zero the diagonal weights are triangular functions
of the positive-index Cartan weights. Their successive slopes
are nonzero, so every prescribed sequence occurs.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {s p : K} {c b w w' : ℕ → K}

/-- Simultaneous realizability at level zero of two descriptions of a highest weight. -/
def Realizes (s p : K) (w c : ℕ → K) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
    (ρ : AffineYangian s p →ₐ[K] Module.End K V) (v : V),
    SimpleHighest (ρ.comp (shifted s p).val) (levelSequence 0 w) v ∧
    DiagonalHighest (ρ.comp (m2ToYangian s p)) c v ∧
    ∀ x : V, x ≠ 0 → ∃ a, ρ (m2ToYangian s p a) x = v

/-- Every Cartan sequence at level zero gives such a realization. -/
theorem exists_values (s p : K) (w : ℕ → K) : ∃ c, Realizes s p w c := by
  obtain ⟨V, _, _, ρ, v, hz, h, hr⟩ := exists_simpleHighest_all s p (levelSequence 0 w)
  have hh : Highest 0 (ρ.comp (m2ToYangian s p)) w v := by
    rw [Highest, M2Highest, atLevel_factor (centralEvaluation_bijective s p) 0 ρ hz]
    exact h
  obtain ⟨d, hd⟩ := M2Highest.diagonal hh
  exact ⟨d, V, _, _, ρ, v, h, hd, hr⟩

/-- The diagonal weights as a function of the Cartan weights. -/
def values (s p : K) (w : ℕ → K) : ℕ → K := (exists_values s p w).choose

/-- Coefficient of the next independent Cartan variable. -/
def slope (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) := (-1 : K)^n * ratInv K (n+1)

/-- The slope in the affine dependence on the highest weight is nonzero. -/
theorem slope_ne (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) : slope K n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by
    intro he
    have h := mul_ratInv K (Nat.succ_pos n)
    rw [he, mul_zero] at h
    exact zero_ne_one h)

/-- Evaluate a correction on the highest line. -/
theorem evaluate {V : Type*} [AddCommGroup V] [Module K V]
    {ρ : AffineYangian s p →ₐ[K] Module.End K V} {v : V}
    (h : SimpleHighest (ρ.comp (shifted s p).val) (levelSequence 0 w) v)
    (k : DiagonalHighest (ρ.comp (m2ToYangian s p)) c v) (n : ℕ) :
    ρ (errorTerm s p n) v = (c n - slope K n * w n) • v := by
  have he := k.weight n
  rw [AlgHom.comp_apply, m2ToYangian_t] at he
  have hw : ρ (psi s p (n+1)) v = w n • v := h.weight (n+1)
  rw [errorTerm, diagonal, map_sub, LinearMap.sub_apply, he, map_smul, LinearMap.smul_apply, hw,
    sub_smul, slope, ← mul_smul]

/-- The correction at n depends only on the earlier diagonal values. -/
theorem triangular (h : Realizes s p w c) (k : Realizes s p w' b) (n : ℕ)
    (e : ∀ i < n, c i = b i) : c n - slope K n * w n = b n - slope K n * w' n := by
  obtain ⟨V, _, _, ρ, v, h₁, h₂, _⟩ := h
  obtain ⟨U, _, _, τ, u, k₁, k₂, _⟩ := k
  have hz : ρ (psi s p 0) v = (0 : K) • v := h₁.weight 0
  have hk : τ (psi s p 0) u = (0 : K) • u := k₁.weight 0
  obtain ⟨r, hr, hr'⟩ := same_error h₂ k₂ e hz hk
  rw [evaluate h₁ h₂] at hr
  rw [evaluate k₁ k₂] at hr'
  exact (smul_left_injective K h₂.ne hr).trans (smul_left_injective K k₂.ne hr').symm

/-- The original diagonal coordinates range over all sequences. -/
theorem values_surjective (s p : K) : Function.Surjective (values s p) :=
  sequence_surjective _ (slope K) (fun x y =>
    triangular (exists_values s p x).choose_spec (exists_values s p y).choose_spec) (slope_ne K)

end W1Infinity.YangianCharts.Diagonal

namespace W1Infinity.YangianCharts

open VertexAlgebraTools

universe u

open W1Infinity.Yangian.Shifted

/-- Every sequence occurs as the actual diagonal weights of a simple highest M2 module,
for arbitrary parameters in a field over the rationals. -/
theorem exists_diagonal {K : Type u} [Field K] [Algebra ℚ K] (s p : K) (c : ℕ → K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (π : M2 s p →ₐ[K] Module.End K V) (v : V), DiagonalHighest π c v ∧
        ∀ x : V, x ≠ 0 → ∃ a, π a x = v := by
  obtain ⟨w, rfl⟩ := Diagonal.values_surjective s p c
  obtain ⟨V, _, _, ρ, v, _, h, k⟩ := (Diagonal.exists_values s p w).choose_spec
  exact ⟨V, _, _, ρ.comp (m2ToYangian s p), v, h, k⟩

end W1Infinity.YangianCharts
