module

public import RectangularW.Conjugation
public import RectangularW.Degenerate.Multiplets

import RectangularW.Symmetries
import VertexAlgebraTools.Algebra.MatrixActions
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The zero modes of all generators on the vectors of degenerate fields

Let `K ≥ 2` be the number of matrix indices, let `Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂` and `ε₃` be units. Let `F` be a space
of vectors in a module of `W_{1+∞}` with matrix coefficients of the type that a degenerate field `φ⁻` or `φ⁺` of the
mass `e` creates from the vacuum (`IsLeftSpace`, `IsRightSpace` in `RectangularW.Degenerate.Multiplets`). The definition
of these spaces contains only the generators `u₀^{ab}` and `u₁^{ab}`, `a ≠ b`. This file determines the action of the
generators of all weights. Let `U_s^{ab} = (u_s^{ab})₍ₛ₎` be their zero modes, and `ρ_{ab} = U_0^{ab} = J^{ab}_0`.

* `IsLeftSpace.act_gen_eq_zero`, `IsRightSpace.act_gen_eq_zero`: the modes that lower the energy annihilate `F`, that
  is, `(u_s^{ab})₍ₙ₎x = 0` for `n > s` and `x ∈ F`.
* `IsLeftSpace.act_gen_mem`, `IsRightSpace.act_gen_mem`: the zero modes `U_s^{ab}` map `F` to itself.
* `IsLeftSpace.recursion`: on a space of the type of `φ⁻`, for `a ≠ b` and all `a'`, `b'`,

  `δ_{a'b} U_{s+1}^{ab'} - δ_{ab'} U_{s+1}^{a'b} = (s+1) (e U_s^{a'b'} ρ_{ab} - ε₃ δ_{a'b} U_s^{ab'})`
  `    + ε₁ (δ_{a'b} ∑_h U_s^{hb'} ρ_{ah} - U_s^{ab'} ρ_{a'b})`.
* `IsLeftSpace.recursion_diag`: for `a ≠ b`

  `(s+1) ε₃ (U_s^{aa} + U_s^{bb}) = (s+1) e (U_s^{ba} ρ_{ab} + U_s^{ab} ρ_{ba})`
  `    + ε₁ (∑_h U_s^{ha} ρ_{ah} + ∑_h U_s^{hb} ρ_{bh} - U_s^{bb} ρ_{aa} - U_s^{aa} ρ_{bb})`.

The parameter `c` does not occur in these equations.

* `IsZeroModeFamily`, `IsZeroModeFamily.map_comm`: **the equations determine all zero modes.** Let `U` and `V` be two
  solutions of the equations on two modules, for the same `ε₁`, `ε₃` and `e`. A linear map that commutes with the
  operators for `s = 0` commutes with all of them.
* `IsLeftSpace.zeroMode_comm`, `IsRightSpace.zeroMode_comm`: so the zero modes of weight one and the mass determine the
  zero modes of the generators of all weights on `F`. For spaces of the type of `φ⁺` they depend also on `c`.
* `IsLeftSpace.act_gen_succ_eq_zero`: if the right side of the first equation vanishes for `s = 0`, then all zero modes
  `U_s^{ab}` with `s ≥ 1` vanish on `F`.

*Proof.* One applies the mode `s + 1` of the product `u₁^{ab}₍₀₎u_s^{a'b'}` to a vector `x ∈ F`. By the commutator
formula this is `-(u_s^{a'b'})₍ₛ₊₁₎(u₁^{ab})₍₀₎x`. The relation at level one expresses `(u₁^{ab})₍₀₎x` by `D` and by the
modes `J_{-1}`, and with the products `J₍ⱼ₎u_s` one obtains zero modes of the fields `u_r`, `r ≤ s`. On the other hand
one can insert the operator product `u₁^{ab}₍₀₎u_s^{a'b'}`. The terms with `u_r`, `r < s`, and the terms with the vacuum
are the same in both calculations. What remains is the first equation. It contains the entries of `u_{s+1}` off the
diagonal and the differences of the diagonal entries. In the sum of the equations for `(a, b; b, a)` and `(b, a; a, b)`
the terms with `u_{s+1}` cancel, and what remains is the second equation. The same calculation for the modes `n > s + 1`
shows that they vanish.

The conjugation of `W_{1+∞}` exchanges the two types of spaces (`IsRightSpace.conj`, `IsRightMultiplet.conj`), and it
maps the zero mode `U_s^{ab}` to a combination of the zero modes `U_r^{ba}`, `r ≤ s` (`MatW1Inf.act_gen_eq_sum_conj`).
So the statements for `φ⁺` follow from those for `φ⁻`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open VertexModule (act)
open Finset.HasAntidiagonal (antidiagonal)

/-! ### The two calculations of a mode of `u₁^{ab}₍₀₎u_s^{a'b'}` -/

namespace MatrixOPE

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  [DecidableEq I] [AddCommGroup M] [Module R M] [VertexModule R V M]
  {ε₁ ε₃ c : R} {u : ℕ → I → I → V} {s : ℕ} {n : ℤ}

/-- The sum `∑_{k+r=s, k≥1} ε₃ᵏ⁻¹ [ε₁c - (r + 1)]ₖ (w_r)₍ₙ₋₁₋ₖ₎x`. It occurs in both calculations. -/
private def lowerTerms (ε₁ ε₃ c : R) (s : ℕ) (n : ℤ) (w : ℕ → V) (x : M) : M :=
  ∑ j ∈ Finset.range s, (ε₃ ^ j * descPoch (ε₁ * c - ((s - (j + 1) + 1 : ℕ) : R)) (j + 1)) •
    act (R := R) (n - 1 - ((j + 1 : ℕ) : ℤ)) (w (s - (j + 1))) x

/-- **The operator `(u_s^{a'b'})₍ₙ₎J^{ab}_{-1}`** on a vector `x` with `(u_s^{a'b'})₍ₙ₎x = 0` is

`δ_{ab'} (u_s^{a'b})₍ₙ₋₁₎x - δ_{a'b} (u_s^{ab'})₍ₙ₋₁₎x`
`  + ∑_{k+r=s, k≥1} ε₃ᵏ⁻¹ [ε₁c - (r + 1)]ₖ (ε₃ δ_{ab'} u_r^{a'b} + ε₁ δ_{ab} u_r^{a'b'})₍ₙ₋₁₋ₖ₎x`
`  + ε₃ˢ c [ε₁c - 1]ₛ (ε₃ δ_{ab'} δ_{a'b} + ε₁ δ_{ab} δ_{a'b'}) |0⟩₍ₙ₋₂₋ₛ₎x`,

where `[y]ₖ = y(y-1)⋯(y-k+1)`. -/
private theorem act_act_current (H : MatrixOPE ε₁ ε₃ c u) (a b a' b' : I) {x : M}
    (hx : act (R := R) n (u s a' b') x = 0) :
    act (R := R) n (u s a' b') (act (R := R) (-1) (u 0 a b) x) =
      dl R a b' • act (R := R) (n - 1) (u s a' b) x - dl R a' b • act (R := R) (n - 1) (u s a b') x +
        (ε₃ * dl R a b') • lowerTerms ε₁ ε₃ c s n (fun r => u r a' b) x +
          (ε₁ * dl R a b) • lowerTerms ε₁ ε₃ c s n (fun r => u r a' b') x +
            (ε₃ ^ s * (c * descPoch (ε₁ * c - 1) s) * (ε₃ * (dl R a b' * dl R a' b) + ε₁ * (dl R a b * dl R a' b'))) •
              act (R := R) (n - 1 - ((s + 1 : ℕ) : ℤ)) (vac (𝕜 := R) (V := V)) x := by
  have hs (k : ℕ) : (-1 : R) ^ (k + 1) * (-ε₃) ^ k = -ε₃ ^ k := by
    rw [neg_pow ε₃, pow_succ]
    linear_combination (-ε₃ ^ k) * ((pow_add (-1 : R) k k).symm.trans (Even.neg_one_pow ⟨k, rfl⟩))
  -- the terms with `u_r`, `r < s`
  have h1 : ∑ j ∈ Finset.range s, (-1 : R) ^ (j + 1) • act (R := R) (n - 1 - ((j + 1 : ℕ) : ℤ))
      (prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (u 0 a b) (u s a' b')) x =
        -((ε₃ * dl R a b') • lowerTerms ε₁ ε₃ c s n (fun r => u r a' b) x +
          (ε₁ * dl R a b) • lowerTerms ε₁ ε₃ c s n (fun r => u r a' b') x) := by
    rw [lowerTerms, lowerTerms, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨r, rfl⟩ : ∃ r, s = r + j + 1 := ⟨s - (j + 1), by have := Finset.mem_range.mp hj; omega⟩
    rw [H.one_succ, show r + j + 1 - (j + 1) = r by omega]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    linear_combination (norm := module) (descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) (j + 1) * hs j) •
      ((ε₃ * dl R a b') • act (R := R) (n - 1 - ((j + 1 : ℕ) : ℤ)) (u r a' b) x +
        (ε₁ * dl R a b) • act (R := R) (n - 1 - ((j + 1 : ℕ) : ℤ)) (u r a' b') x)
  rw [act_act_neg_one_of_eq_zero (N := s + 2) (fun j hj => H.one_gt (by omega) a b a' b') hx, Finset.sum_range_succ,
    H.one_top, Finset.sum_range_succ', h1, Nat.cast_zero, sub_zero, H.one_zero]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, pow_zero, one_smul]
  linear_combination (norm := module) (-(c * descPoch (ε₁ * c - 1) s) *
    (ε₃ * (dl R a b' * dl R a' b) + ε₁ * (dl R a b * dl R a' b')) * hs s) •
      act (R := R) (n - 1 - ((s + 1 : ℕ) : ℤ)) (vac (𝕜 := R) (V := V)) x

omit [DecidableEq I] in
/-- The modes of the sums `tail` in the operator products, on a vector that the positive modes annihilate. -/
private theorem act_tail {f : ℕ → R} {g : R} (hf : ∀ j, f (j + 1) * (-1) ^ (j + 1) = g * ε₃ ^ j) (a b a' b' : I)
    {x : M} (hJ : ∀ i : ℤ, 0 < i → act (R := R) i (u 0 a b) x = 0)
    (hu : ∀ r < s, ∀ i : ℤ, n ≤ i → act (R := R) i (u r a' b') x = 0) :
    act (R := R) n (tail f (ε₁ * c) u s a b a' b') x =
      f 0 • act (R := R) n (prod (𝕜 := R) (-1) (u 0 a b) (u s a' b')) x +
        g • lowerTerms ε₁ ε₃ c s n (fun r => u r a' b') (act (R := R) 0 (u 0 a b) x) := by
  have h1 : tail f (ε₁ * c) u s a b a' b' = f 0 • prod (𝕜 := R) (-1) (u 0 a b) (u s a' b') +
      ∑ j ∈ Finset.range s, (f (j + 1) * descPoch (ε₁ * c - ((s - (j + 1) + 1 : ℕ) : R)) (j + 1)) •
        prod (𝕜 := R) (-1 - ((j + 1 : ℕ) : ℤ)) (u 0 a b) (u (s - (j + 1)) a' b') := by
    rw [tail, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', add_comm]
    simp
  rw [h1, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, lowerTerms,
    Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [map_smul, LinearMap.smul_apply,
    act_prod_neg_of_positive (j + 1) hJ (hu _ (by have := Finset.mem_range.mp hj; omega))]
  linear_combination (norm := module) (descPoch (ε₁ * c - ((s - (j + 1) + 1 : ℕ) : R)) (j + 1) * hf j) •
    act (R := R) (n - 1 - ((j + 1 : ℕ) : ℤ)) (u (s - (j + 1)) a' b') (act (R := R) 0 (u 0 a b) x)

/-- **The comparison of the two calculations.** Here `u` is any family with the operator products of the generators, `F`
a subspace with the properties of a space of the type of `φ⁻`, and `E` is the operator `eD`. In the difference of the
two expressions for `(u₁^{ab}₍₀₎u_s^{a'b'})₍ₙ₎x`, `n > s`, the terms with `u_r`, `r < s`, and those with the vacuum
cancel. -/
private theorem compare [Fintype I] (H : MatrixOPE ε₁ ε₃ c u) {E : Module.End R M} {e : R} {F : Submodule R M}
    (hE : ∀ (v : V) (n : ℤ) (x : M), E (act (R := R) n v x) = act (R := R) n v (E x) -
      (n * e) • act (R := R) (n - 1) v x)
    (hJ : ∀ (a b : I) (n : ℤ), 0 < n → ∀ x ∈ F, act (R := R) n (u 0 a b) x = 0)
    (hJ0 : ∀ a b : I, ∀ x ∈ F, act (R := R) 0 (u 0 a b) x ∈ F)
    (hnull : ∀ a b : I, a ≠ b → ∀ x ∈ F, act (R := R) 0 (u 1 a b) x = -E (act (R := R) 0 (u 0 a b) x) +
      ε₁ • ∑ h, act (R := R) (-1) (u 0 h b) (act (R := R) 0 (u 0 a h) x))
    (hn : (s : ℤ) < n) (hlow : ∀ r < s, ∀ (a b : I) (i : ℤ), (r : ℤ) < i → ∀ x ∈ F, act (R := R) i (u r a b) x = 0)
    {a b : I} (hab : a ≠ b) (a' b' : I) (h0 : ∀ x ∈ F, act (R := R) n (u s a' b') x = 0) {x : M} (hx : x ∈ F) :
    dl R a' b • act (R := R) n (u (s + 1) a b') x - dl R a b' • act (R := R) n (u (s + 1) a' b) x +
        (n * ε₃ * dl R a' b) • act (R := R) (n - 1) (u s a b') x +
          ε₁ • (act (R := R) n (prod (𝕜 := R) (-1) (u 0 a' b) (u s a b')) x -
            act (R := R) n (prod (𝕜 := R) (-1) (u 0 a b') (u s a' b)) x) =
      (n * e) • act (R := R) (n - 1) (u s a' b') (act (R := R) 0 (u 0 a b) x) +
        ε₁ • (dl R a' b • ∑ h, act (R := R) (n - 1) (u s h b') (act (R := R) 0 (u 0 a h) x) -
          act (R := R) (n - 1) (u s a' b) (act (R := R) 0 (u 0 a b') x)) := by
  -- the first calculation, with the commutator formula and the relation at level one
  have h1 := act_zero_act (R := R) (u 1 a b) (u s a' b') n x
  rw [h0 x hx, map_zero, hnull a b hab x hx, map_add, map_neg, map_smul, map_sum] at h1
  have h2 := hE (u s a' b') n (act (R := R) 0 (u 0 a b) x)
  rw [h0 _ (hJ0 a b x hx), map_zero] at h2
  rw [Finset.sum_congr rfl fun h _ => act_act_current H h b a' b' (h0 _ (hJ0 a h x hx))] at h1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, add_smul, sum_dl_smul'] at h1
  -- the second calculation, with the operator product
  have hs (j : ℕ) : (-ε₃) ^ j * (-1) ^ j = ε₃ ^ j := by rw [← mul_pow, mul_neg_one, neg_neg]
  have h3 : act (R := R) n (tail (fun k => (-ε₃) ^ k) (ε₁ * c) u s a b' a' b) x = _ :=
    act_tail (ε₃ := ε₃) (g := ε₃) (fun j => (hs _).trans (pow_succ' ε₃ j)) a b' a' b (fun i hi => hJ a b' i hi x hx)
      fun r hr i hi => hlow r hr a' b i (by omega) x hx
  have h4 : act (R := R) n (tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s a b a' b') x = _ :=
    act_tail (ε₃ := ε₃) (g := -1) (fun j => by
      rw [ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel, pow_succ, ← mul_assoc, hs, mul_comm]) a b a' b'
        (fun i hi => hJ a b i hi x hx) fun r hr i hi => hlow r hr a' b' i (by omega) x hx
  have h5 (b' : I) := act_prod_neg_of_positive (R := R) (n := n) (b := vac (𝕜 := R) (V := V)) (s + 1)
    (fun i hi => hJ a b' i hi x hx) fun i hi => VertexModule.vac_ne i x (by omega)
  rw [H.two_zero a b hab] at h1
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    VertexModule.act_T, h3, h4, h5, ite_true, descPoch_succ_left] at h1
  have h6 : (-ε₃) ^ (s + 1) * (-1) ^ (s + 1) = ε₃ ^ s * ε₃ := (hs _).trans (pow_succ ε₃ s)
  have h7 : (-ε₃) ^ s * (-1) ^ (s + 1) = -ε₃ ^ s := by rw [pow_succ, ← mul_assoc, hs, mul_neg_one]
  linear_combination (norm := module) -h2 - h1 + (ε₁ * c * descPoch (ε₁ * c - 1) s * dl R a' b * h6) •
    act (R := R) (n - 1 - ((s + 1 : ℕ) : ℤ)) (vac (𝕜 := R) (V := V)) (act (R := R) 0 (u 0 a b') x) -
      (ε₁ * (ε₁ * c * descPoch (ε₁ * c - 1) s) * dl R a' b' * h7) •
        act (R := R) (n - 1 - ((s + 1 : ℕ) : ℤ)) (vac (𝕜 := R) (V := V)) (act (R := R) 0 (u 0 a b) x)

end MatrixOPE

/-! ### The equations for the zero modes -/

section Family

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I] [Fintype I] {N : Type*} [AddCommGroup N] [Module R N]

/-- **The equations for the zero modes.** Operators `U_s^{ab}`, `s = 0, 1, 2, …`, on a module are a solution for the
numbers `ε₁`, `ε₃` and the mass `e` if they satisfy the two equations at the beginning of the file, with
`ρ_{ab} = U_0^{ab}`. The zero modes of the generators on a space of the type of `φ⁻` are an example
(`IsLeftSpace.isZeroModeFamily`). -/
structure IsZeroModeFamily (ε₁ ε₃ e : R) (U : ℕ → I → I → Module.End R N) : Prop where
  /-- The equation for the entries of `U_{s+1}` off the diagonal and the differences of diagonal entries. -/
  step : ∀ {a b : I}, a ≠ b → ∀ (s : ℕ) (a' b' : I) (x : N),
    dl R a' b • U (s + 1) a b' x - dl R a b' • U (s + 1) a' b x =
      ((s + 1 : ℕ) : R) • (e • U s a' b' (U 0 a b x) - (ε₃ * dl R a' b) • U s a b' x) +
        ε₁ • (dl R a' b • ∑ h, U s h b' (U 0 a h x) - U s a b' (U 0 a' b x))
  /-- The equation for the sums of two diagonal entries. -/
  diag : ∀ {a b : I}, a ≠ b → ∀ (s : ℕ) (x : N), (((s + 1 : ℕ) : R) * ε₃) • (U s a a x + U s b b x) =
    (((s + 1 : ℕ) : R) * e) • (U s b a (U 0 a b x) + U s a b (U 0 b a x)) +
      ε₁ • (∑ h, U s h a (U 0 a h x) + ∑ h, U s h b (U 0 b h x) - U s b b (U 0 a a x) - U s a a (U 0 b b x))

variable [Algebra ℚ R] [Nontrivial I] {P : Type*} [AddCommGroup P] [Module R P]

/-- **How the equations determine the entries.** Let `D^{ab}` be maps such that `δ_{a'b} D^{ab'} - δ_{ab'} D^{a'b}` maps
`F` to a subspace `S` for `a ≠ b`, and such that the second equation holds for `D` in the place of `U_s`, up to elements
of `S`. Then all `D^{ab}` map `F` to `S`: first the entries off the diagonal and the differences of diagonal entries,
and then the sums of two diagonal entries. -/
private theorem mem_of_relations {D : I → I → N → P} {ρ : I → I → N → N} {F : Submodule R N} {S : Submodule R P}
    {r r' ε₁ : R} (hr : IsUnit r) (hρ : ∀ a b, ∀ x ∈ F, ρ a b x ∈ F)
    (h1 : ∀ a b : I, a ≠ b → ∀ a' b', ∀ x ∈ F, dl R a' b • D a b' x - dl R a b' • D a' b x ∈ S)
    (h2 : ∀ a b : I, a ≠ b → ∀ x ∈ F, r • (D a a x + D b b x) - (r' • (D b a (ρ a b x) + D a b (ρ b a x)) +
      ε₁ • (∑ h, D h a (ρ a h x) + ∑ h, D h b (ρ b h x) - D b b (ρ a a x) - D a a (ρ b b x))) ∈ S)
    (a b : I) {x : N} (hx : x ∈ F) : D a b x ∈ S := by
  -- the entries off the diagonal, and the differences of diagonal entries
  have h3 : ∀ a b : I, a ≠ b → ∀ x ∈ F, D a b x ∈ S := fun a b hab x hx => by
    simpa [dl_ne hab] using h1 a b hab b b x hx
  have h4 : ∀ a b : I, ∀ x ∈ F, D a a x - D b b x ∈ S := fun a b x hx => by
    rcases eq_or_ne a b with rfl | hab
    · rw [sub_self]
      exact zero_mem S
    · simpa using h1 a b hab b a x hx
  have h5 : ∀ a : I, ∀ x ∈ F, ∑ h, D h a (ρ a h x) - D a a (ρ a a x) ∈ S := fun a x hx => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
    exact sum_mem fun h hh => h3 h a (Finset.ne_of_mem_erase hh) _ (hρ _ _ x hx)
  rcases ne_or_eq a b with hab | rfl
  · exact h3 a b hab x hx
  -- the sum of two diagonal entries
  obtain ⟨b, hab⟩ := exists_ne a
  have h6 : r • (D a a x + D b b x) ∈ S := by
    have h7 := S.smul_mem r' (add_mem (h3 b a hab _ (hρ a b x hx)) (h3 a b hab.symm _ (hρ b a x hx)))
    have h8 := S.smul_mem ε₁ (add_mem (add_mem (h5 a x hx) (h5 b x hx))
      (sub_mem (h4 a b _ (hρ a a x hx)) (h4 a b _ (hρ b b x hx))))
    refine (congrArg (· ∈ S) ?_).mp (add_mem (add_mem (h2 a b hab.symm x hx) h7) h8)
    module
  have h7 := add_mem ((S.smul_mem_iff_of_isUnit hr).mp h6) (h4 a b x hx)
  refine mem_of_natCast_smul_mem (R := R) two_ne_zero ((congrArg (· ∈ S) ?_).mp h7)
  push_cast
  module

/-- **The equations determine the operators.** Let `U` and `V` be solutions for the same `ε₁`, `ε₃` and `e`, and let
`ε₃` be a unit. A linear map that commutes with the operators for `s = 0` commutes with all of them. -/
theorem IsZeroModeFamily.map_comm {ε₁ ε₃ e : R} {U : ℕ → I → I → Module.End R N} {V : ℕ → I → I → Module.End R P}
    (hU : IsZeroModeFamily ε₁ ε₃ e U) (hV : IsZeroModeFamily ε₁ ε₃ e V) (hε₃ : IsUnit ε₃) {φ : N →ₗ[R] P}
    (h0 : ∀ a b x, V 0 a b (φ x) = φ (U 0 a b x)) (s : ℕ) (a b : I) (x : N) : V s a b (φ x) = φ (U s a b x) := by
  induction s generalizing a b x with
  | zero => exact h0 a b x
  | succ s ih =>
    refine sub_eq_zero.mp ((Submodule.mem_bot R).mp (mem_of_relations
      (D := fun a b x => V (s + 1) a b (φ x) - φ (U (s + 1) a b x)) (ρ := fun a b x => U 0 a b x) (F := ⊤)
        (r' := ((s + 1 + 1 : ℕ) : R) * e) (ε₁ := ε₁) ((isUnit_natCast_of_pos (R := R) (Nat.succ_pos (s + 1))).mul hε₃)
          (fun _ _ _ _ => Submodule.mem_top) (fun a b hab a' b' x _ => (Submodule.mem_bot R).mpr ?_)
            (fun a b hab x _ => (Submodule.mem_bot R).mpr ?_) a b (Submodule.mem_top (x := x))))
    · have h1 := hV.step hab s a' b' (φ x)
      have h2 := congrArg φ (hU.step hab s a' b' x)
      simp only [map_add, map_sub, map_smul, map_sum, h0, ih] at h1 h2
      linear_combination (norm := module) h1 - h2
    · have h1 := hV.diag hab (s + 1) (φ x)
      have h2 := congrArg φ (hU.diag hab (s + 1) x)
      simp only [map_add, map_sub, map_smul, map_sum, h0] at h1 h2
      simp only [Finset.sum_sub_distrib]
      linear_combination (norm := module) h1 - h2

end Family

open MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ : R} {ε₂ : Rˣ} {ε₃ c e : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] {F : Submodule R M}

/-! ### Spaces of the type of `φ⁻` -/

namespace IsLeftSpace

variable (h : IsLeftSpace (I := I) ε₁ ε₂ ε₃ c e F) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)
include h hε

/-- The comparison of the two calculations, for the generators. -/
private theorem compare {s : ℕ} {n : ℤ} (hn : (s : ℤ) < n)
    (hlow : ∀ r < s, ∀ (a b : I) (i : ℤ), (r : ℤ) < i → ∀ x ∈ F, act (R := R) i (gen ε₁ ε₃ c r a b) x = 0)
    {a b : I} (hab : a ≠ b) (a' b' : I) (h0 : ∀ x ∈ F, act (R := R) n (gen ε₁ ε₃ c s a' b') x = 0)
    {x : M} (hx : x ∈ F) :
    dl R a' b • act (R := R) n (gen ε₁ ε₃ c (s + 1) a b') x - dl R a b' • act (R := R) n (gen ε₁ ε₃ c (s + 1) a' b) x +
        (n * ε₃ * dl R a' b) • act (R := R) (n - 1) (gen ε₁ ε₃ c s a b') x +
          ε₁ • (act (R := R) n (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 a' b) (gen ε₁ ε₃ c s a b')) x -
            act (R := R) n (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 a b') (gen ε₁ ε₃ c s a' b)) x) =
      (n * e) • act (R := R) (n - 1) (gen ε₁ ε₃ c s a' b') (modeJ ε₁ ε₃ c M a b 0 x) +
        ε₁ • (dl R a' b • ∑ h, act (R := R) (n - 1) (gen ε₁ ε₃ c s h b') (modeJ ε₁ ε₃ c M a h 0 x) -
          act (R := R) (n - 1) (gen ε₁ ε₃ c s a' b) (modeJ ε₁ ε₃ c M a b' 0 x)) := by
  refine MatrixOPE.compare gen_matrixOPE (E := e • translationOp (I := I) ε₁ ε₂ ε₃ c M) (fun v n x => ?_) h.positive
    h.zeroMode_mem h.null hn hlow hab a' b' h0 hx
  rw [LinearMap.smul_apply, LinearMap.smul_apply, translationOp_act hε, map_smul]
  module

/-- The first equation for all modes `n > s`. -/
private theorem mode_recursion {s : ℕ} {n : ℤ} (hn : (s : ℤ) < n)
    (hs : ∀ r ≤ s, ∀ (a b : I) (i : ℤ), (r : ℤ) < i → ∀ x ∈ F, act (R := R) i (gen ε₁ ε₃ c r a b) x = 0)
    {a b : I} (hab : a ≠ b) (a' b' : I) {x : M} (hx : x ∈ F) :
    dl R a' b • act (R := R) n (gen ε₁ ε₃ c (s + 1) a b') x - dl R a b' • act (R := R) n (gen ε₁ ε₃ c (s + 1) a' b) x =
      (n : R) • (e • act (R := R) (n - 1) (gen ε₁ ε₃ c s a' b') (modeJ ε₁ ε₃ c M a b 0 x) -
        (ε₃ * dl R a' b) • act (R := R) (n - 1) (gen ε₁ ε₃ c s a b') x) +
        ε₁ • (dl R a' b • ∑ h, act (R := R) (n - 1) (gen ε₁ ε₃ c s h b') (modeJ ε₁ ε₃ c M a h 0 x) -
          act (R := R) (n - 1) (gen ε₁ ε₃ c s a b') (modeJ ε₁ ε₃ c M a' b 0 x)) := by
  have h1 := h.compare hε hn (fun r hr => hs r hr.le) hab a' b' (hs s le_rfl a' b' n hn) hx
  -- the normally ordered products
  have h2 (a b a' b' : I) : act (R := R) n (prod (𝕜 := R) (-1) (gen ε₁ ε₃ c 0 a b) (gen ε₁ ε₃ c s a' b')) x =
      act (R := R) (n - 1) (gen ε₁ ε₃ c s a' b') (modeJ ε₁ ε₃ c M a b 0 x) := by
    have h3 := act_prod_neg_of_positive (R := R) (n := n) 0 (fun i hi => h.positive a b i hi x hx)
      fun i hi => hs s le_rfl a' b' i (by omega) x hx
    rwa [Nat.cast_zero, sub_zero, pow_zero, one_smul, sub_zero] at h3
  rw [h2, h2] at h1
  linear_combination (norm := module) h1

/-- The second equation for all modes `n > s`. Only the entries of `u_s` off the diagonal have to annihilate `F`. -/
private theorem mode_recursion_diag {s : ℕ} {n : ℤ} (hn : (s : ℤ) < n)
    (hlow : ∀ r < s, ∀ (a b : I) (i : ℤ), (r : ℤ) < i → ∀ x ∈ F, act (R := R) i (gen ε₁ ε₃ c r a b) x = 0)
    (hs : ∀ a b : I, a ≠ b → ∀ x ∈ F, act (R := R) n (gen ε₁ ε₃ c s a b) x = 0)
    {a b : I} (hab : a ≠ b) {x : M} (hx : x ∈ F) :
    (n * ε₃) • (act (R := R) (n - 1) (gen ε₁ ε₃ c s a a) x + act (R := R) (n - 1) (gen ε₁ ε₃ c s b b) x) =
      (n * e) • (act (R := R) (n - 1) (gen ε₁ ε₃ c s b a) (modeJ ε₁ ε₃ c M a b 0 x) +
        act (R := R) (n - 1) (gen ε₁ ε₃ c s a b) (modeJ ε₁ ε₃ c M b a 0 x)) +
      ε₁ • (∑ h, act (R := R) (n - 1) (gen ε₁ ε₃ c s h a) (modeJ ε₁ ε₃ c M a h 0 x) +
        ∑ h, act (R := R) (n - 1) (gen ε₁ ε₃ c s h b) (modeJ ε₁ ε₃ c M b h 0 x) -
          act (R := R) (n - 1) (gen ε₁ ε₃ c s b b) (modeJ ε₁ ε₃ c M a a 0 x) -
            act (R := R) (n - 1) (gen ε₁ ε₃ c s a a) (modeJ ε₁ ε₃ c M b b 0 x)) := by
  have h1 := h.compare hε hn hlow hab b a (hs b a hab.symm) hx
  have h2 := h.compare hε hn hlow hab.symm a b (hs a b hab) hx
  simp only [dl_self, one_smul, mul_one] at h1 h2
  linear_combination (norm := module) h1 + h2

/-- The modes `n > s` of the generators annihilate `F`, and the zero modes preserve it, as one statement: the modes map
`F` to `S`, where `S = 0` is allowed for `n > s`, and `S = F` for `n = s`. -/
private theorem act_gen_mem_of (hε₃ : IsUnit ε₃) (s : ℕ) (a b : I) (n : ℤ) (S : Submodule R M)
    (hS : (s : ℤ) < n ∨ n = s ∧ F ≤ S) : ∀ x ∈ F, act (R := R) n (gen ε₁ ε₃ c s a b) x ∈ S := by
  induction s using Nat.strong_induction_on generalizing a b n S with
  | _ s ih =>
    cases s with
    | zero =>
      rintro x hx
      rcases hS with hn | ⟨rfl, hS⟩
      · exact (congrArg (· ∈ S) (h.positive a b n hn x hx)).mpr (zero_mem S)
      · exact hS (h.zeroMode_mem a b x hx)
    | succ s =>
      have h0 : ∀ r ≤ s, ∀ (a b : I) (i : ℤ), (r : ℤ) < i → ∀ x ∈ F, act (R := R) i (gen ε₁ ε₃ c r a b) x = 0 :=
        fun r hr a b i hi x hx => (Submodule.mem_bot R).mp (ih r (by omega) a b i ⊥ (Or.inl hi) x hx)
      -- the entries off the diagonal
      have hs : ∀ a b : I, a ≠ b → ∀ n : ℤ, ((s + 1 : ℕ) : ℤ) < n → ∀ x ∈ F,
          act (R := R) n (gen ε₁ ε₃ c (s + 1) a b) x = 0 := fun a b hab n hn x hx => by
        have h1 := h.mode_recursion hε (n := n) (by omega) h0 hab b b hx
        rw [dl_self, dl_ne hab, one_smul, zero_smul, sub_zero] at h1
        rw [h1]
        simp only [h0 s le_rfl _ _ (n - 1) (by omega) _ (h.zeroMode_mem _ _ x hx),
          h0 s le_rfl _ _ (n - 1) (by omega) x hx, smul_zero, sub_self, Finset.sum_const_zero, add_zero]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
      have hr : IsUnit (((n + 1 : ℤ) : R) * ε₃) := by
        refine IsUnit.mul ?_ hε₃
        rw [hm]
        exact_mod_cast isUnit_natCast_of_pos (R := R) (Nat.succ_pos m)
      refine fun x hx => mem_of_relations (D := fun a b x => act (R := R) n (gen ε₁ ε₃ c (s + 1) a b) x)
        (ρ := fun a b x => modeJ ε₁ ε₃ c M a b 0 x) (r' := ((n + 1 : ℤ) : R) * e) (ε₁ := ε₁) hr h.zeroMode_mem
          (fun a b hab a' b' x hx => ?_) (fun a b hab x hx => ?_) a b hx
      · rw [h.mode_recursion hε (n := n) (by omega) h0 hab a' b' hx]
        have h1 (a b : I) (y : M) (hy : y ∈ F) : act (R := R) (n - 1) (gen ε₁ ε₃ c s a b) y ∈ S :=
          ih s (by omega) a b _ S (hS.imp (by omega) fun h => ⟨by omega, h.2⟩) y hy
        have hJ (a b : I) := h.zeroMode_mem a b x hx
        exact add_mem (S.smul_mem _ (sub_mem (S.smul_mem _ (h1 _ _ _ (hJ _ _))) (S.smul_mem _ (h1 _ _ _ hx))))
          (S.smul_mem _ (sub_mem (S.smul_mem _ (sum_mem fun _ _ => h1 _ _ _ (hJ _ _))) (h1 _ _ _ (hJ _ _))))
      · have h1 := h.mode_recursion_diag hε (s := s + 1) (n := n + 1) (by omega)
          (fun r hr => h0 r (by omega)) (fun a b hab => hs a b hab _ (by omega)) hab hx
        rw [add_sub_cancel_right] at h1
        rw [h1, sub_self]
        exact zero_mem S

/-- **The modes that lower the energy vanish**: `(u_s^{ab})₍ₙ₎x = 0` for `n > s`, all `a`, `b` and all vectors `x` of a
space of the type of `φ⁻`. -/
theorem act_gen_eq_zero (hε₃ : IsUnit ε₃) (s : ℕ) (a b : I) {n : ℤ} (hn : (s : ℤ) < n) {x : M} (hx : x ∈ F) :
    act (R := R) n (gen ε₁ ε₃ c s a b) x = 0 :=
  (Submodule.mem_bot R).mp (h.act_gen_mem_of hε hε₃ s a b n ⊥ (Or.inl hn) x hx)

/-- **The zero modes preserve the space**: `U_s^{ab} = (u_s^{ab})₍ₛ₎` maps a space of the type of `φ⁻` to itself. -/
theorem act_gen_mem (hε₃ : IsUnit ε₃) (s : ℕ) (a b : I) {x : M} (hx : x ∈ F) :
    act (R := R) s (gen ε₁ ε₃ c s a b) x ∈ F := h.act_gen_mem_of hε hε₃ s a b s F (Or.inr ⟨rfl, le_rfl⟩) x hx

/-- **The recursion for the zero modes** `U_s^{ab} = (u_s^{ab})₍ₛ₎` on a space of the type of `φ⁻` with the mass `e`:
for `a ≠ b` and all `a'`, `b'`

`δ_{a'b} U_{s+1}^{ab'} - δ_{ab'} U_{s+1}^{a'b} = (s+1) (e U_s^{a'b'} J^{ab}_0 - ε₃ δ_{a'b} U_s^{ab'})`
`    + ε₁ (δ_{a'b} ∑_h U_s^{hb'} J^{ah}_0 - U_s^{ab'} J^{a'b}_0)`. -/
theorem recursion (hε₃ : IsUnit ε₃) {a b : I} (hab : a ≠ b) (s : ℕ) (a' b' : I) {x : M} (hx : x ∈ F) :
    dl R a' b • act (R := R) ((s + 1 : ℕ) : ℤ) (gen ε₁ ε₃ c (s + 1) a b') x -
        dl R a b' • act (R := R) ((s + 1 : ℕ) : ℤ) (gen ε₁ ε₃ c (s + 1) a' b) x =
      ((s + 1 : ℕ) : R) • (e • act (R := R) s (gen ε₁ ε₃ c s a' b') (modeJ ε₁ ε₃ c M a b 0 x) -
        (ε₃ * dl R a' b) • act (R := R) s (gen ε₁ ε₃ c s a b') x) +
      ε₁ • (dl R a' b • ∑ h, act (R := R) s (gen ε₁ ε₃ c s h b') (modeJ ε₁ ε₃ c M a h 0 x) -
        act (R := R) s (gen ε₁ ε₃ c s a b') (modeJ ε₁ ε₃ c M a' b 0 x)) := by
  have h1 := h.mode_recursion hε (s := s) (n := ((s + 1 : ℕ) : ℤ)) (by omega)
    (fun r _ a b i hi x hx => h.act_gen_eq_zero hε hε₃ r a b hi hx) hab a' b' hx
  rwa [show ((s + 1 : ℕ) : ℤ) - 1 = s by omega, Int.cast_natCast] at h1

/-- **The equation for the sums of two diagonal entries**: for `a ≠ b`

`(s+1) ε₃ (U_s^{aa} + U_s^{bb}) = (s+1) e (U_s^{ba} J^{ab}_0 + U_s^{ab} J^{ba}_0)`
`    + ε₁ (∑_h U_s^{ha} J^{ah}_0 + ∑_h U_s^{hb} J^{bh}_0 - U_s^{bb} J^{aa}_0 - U_s^{aa} J^{bb}_0)`.

The right side contains only entries off the diagonal and the difference `U_s^{aa} - U_s^{bb}`. For `s = 0` this is a
condition on the action of the `J^{ab}_0`. -/
theorem recursion_diag (hε₃ : IsUnit ε₃) {a b : I} (hab : a ≠ b) (s : ℕ) {x : M} (hx : x ∈ F) :
    (((s + 1 : ℕ) : R) * ε₃) • (act (R := R) s (gen ε₁ ε₃ c s a a) x + act (R := R) s (gen ε₁ ε₃ c s b b) x) =
      (((s + 1 : ℕ) : R) * e) • (act (R := R) s (gen ε₁ ε₃ c s b a) (modeJ ε₁ ε₃ c M a b 0 x) +
        act (R := R) s (gen ε₁ ε₃ c s a b) (modeJ ε₁ ε₃ c M b a 0 x)) +
      ε₁ • (∑ h, act (R := R) s (gen ε₁ ε₃ c s h a) (modeJ ε₁ ε₃ c M a h 0 x) +
        ∑ h, act (R := R) s (gen ε₁ ε₃ c s h b) (modeJ ε₁ ε₃ c M b h 0 x) -
          act (R := R) s (gen ε₁ ε₃ c s b b) (modeJ ε₁ ε₃ c M a a 0 x) -
            act (R := R) s (gen ε₁ ε₃ c s a a) (modeJ ε₁ ε₃ c M b b 0 x)) := by
  have h1 := h.mode_recursion_diag hε (s := s) (n := ((s + 1 : ℕ) : ℤ)) (by omega)
    (fun r _ a b i hi x hx => h.act_gen_eq_zero hε hε₃ r a b hi hx)
      (fun a b _ x hx => h.act_gen_eq_zero hε hε₃ s a b (by omega) hx) hab hx
  rwa [show ((s + 1 : ℕ) : ℤ) - 1 = s by omega, Int.cast_natCast] at h1

/-- The zero mode `U_s^{ab} = (u_s^{ab})₍ₛ₎` as an operator on a space of the type of `φ⁻`. -/
def zeroMode (hε₃ : IsUnit ε₃) (s : ℕ) (a b : I) : Module.End R F :=
  (act (R := R) s (gen ε₁ ε₃ c s a b)).restrict fun _ hx => h.act_gen_mem hε hε₃ s a b hx

/-- The values of the operators `zeroMode`, as vectors of the module. -/
theorem coe_zeroMode (hε₃ : IsUnit ε₃) (s : ℕ) (a b : I) (x : F) :
    (h.zeroMode hε hε₃ s a b x : M) = act (R := R) s (gen ε₁ ε₃ c s a b) (x : M) := rfl

/-- **The zero modes on a space of the type of `φ⁻` solve the equations** of `IsZeroModeFamily`. -/
theorem isZeroModeFamily (hε₃ : IsUnit ε₃) : IsZeroModeFamily ε₁ ε₃ e (h.zeroMode hε hε₃) where
  step hab s a' b' x := Subtype.ext (by
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, coe_zeroMode]
    exact h.recursion hε hε₃ hab s a' b' x.2)
  diag hab s x := Subtype.ext (by
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, coe_zeroMode]
    exact h.recursion_diag hε hε₃ hab s x.2)

/-- **The zero modes of weight one determine all zero modes.** Let `V` be a solution of the equations of
`IsZeroModeFamily` on a module `N`, for example the zero modes on another space of the type of `φ⁻` with the same mass.
If a linear map `φ` from `N` to the space `F` commutes with the operators for `s = 0`, then it commutes with the zero
modes of the generators of all weights. -/
theorem act_gen_comm (hε₃ : IsUnit ε₃) {N : Type*} [AddCommGroup N] [Module R N] {V : ℕ → I → I → Module.End R N}
    (hV : IsZeroModeFamily ε₁ ε₃ e V) {φ : N →ₗ[R] M} (hφ : ∀ x, φ x ∈ F)
    (h0 : ∀ a b x, modeJ ε₁ ε₃ c M a b 0 (φ x) = φ (V 0 a b x)) (s : ℕ) (a b : I) (x : N) :
    act (R := R) s (gen ε₁ ε₃ c s a b) (φ x) = φ (V s a b x) :=
  congrArg Subtype.val (hV.map_comm (h.isZeroModeFamily hε hε₃) hε₃ (φ := φ.codRestrict F hφ)
    (fun a b x => Subtype.ext (h0 a b x)) s a b x)

/-- **Two spaces with the same zero modes of weight one.** Let `F` and `F'` be spaces of the type of `φ⁻` with the same
mass, in modules with the same `ε₁`, `ε₃`, but possibly with different parameters `c`. A linear map from `F` to `F'`
that commutes with the zero modes of weight one commutes with the zero modes of the generators of all weights. -/
theorem zeroMode_comm (hε₃ : IsUnit ε₃) {c' : R} {M' : Type*} [AddCommGroup M'] [Module R M']
    [VertexModule R (MatW1Inf I R ε₁ ε₃ c') M'] {F' : Submodule R M'} (h' : IsLeftSpace (I := I) ε₁ ε₂ ε₃ c' e F')
    {φ : F →ₗ[R] F'} (h0 : ∀ a b x, h'.zeroMode hε hε₃ 0 a b (φ x) = φ (h.zeroMode hε hε₃ 0 a b x))
    (s : ℕ) (a b : I) (x : F) : h'.zeroMode hε hε₃ s a b (φ x) = φ (h.zeroMode hε hε₃ s a b x) :=
  (h.isZeroModeFamily hε hε₃).map_comm (h'.isZeroModeFamily hε hε₃) hε₃ h0 s a b x

/-- **A criterion for the vanishing of the zero modes.** If the right side of the recursion vanishes for `s = 0`, then
the zero modes `U_s^{ab}` with `s ≥ 1` annihilate `F`. -/
theorem act_gen_succ_eq_zero (hε₃ : IsUnit ε₃)
    (h0 : ∀ a b : I, a ≠ b → ∀ a' b', ∀ x ∈ F, e • modeJ ε₁ ε₃ c M a' b' 0 (modeJ ε₁ ε₃ c M a b 0 x) -
      (ε₃ * dl R a' b) • modeJ ε₁ ε₃ c M a b' 0 x +
        ε₁ • (dl R a' b • ∑ h, modeJ ε₁ ε₃ c M h b' 0 (modeJ ε₁ ε₃ c M a h 0 x) -
          modeJ ε₁ ε₃ c M a b' 0 (modeJ ε₁ ε₃ c M a' b 0 x)) = 0) (s : ℕ) (a b : I) {x : M} (hx : x ∈ F) :
    act (R := R) ((s + 1 : ℕ) : ℤ) (gen ε₁ ε₃ c (s + 1) a b) x = 0 := by
  -- the zero modes of weight one, together with zero for all other weights, are a solution
  let U := h.zeroMode hε hε₃ 0
  have hV : IsZeroModeFamily ε₁ ε₃ e fun s a b => s.casesOn (U a b) 0 := by
    refine ⟨fun {a b} hab s a' b' x => ?_, fun {a b} hab s x => ?_⟩
    · cases s with
      | zero =>
        change dl R a' b • (0 : F) - dl R a b' • (0 : F) = ((0 + 1 : ℕ) : R) •
          (e • U a' b' (U a b x) - (ε₃ * dl R a' b) • U a b' x) +
            ε₁ • (dl R a' b • ∑ h, U h b' (U a h x) - U a b' (U a' b x))
        refine Subtype.ext ?_
        rw [smul_zero, smul_zero, sub_zero, zero_add, Nat.cast_one, one_smul]
        simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
        exact (h0 a b hab a' b' x x.2).symm
      | succ s => simp
    · cases s with
      | zero => exact (h.isZeroModeFamily hε hε₃).diag hab 0 x
      | succ s => simp
  exact (h.act_gen_comm hε hε₃ hV (φ := F.subtype) (fun x => x.2) (fun a b x => rfl) (s + 1) a b ⟨x, hx⟩).trans
    (map_zero F.subtype)

end IsLeftSpace

/-- **The zero modes on a multiplet.** Let the vectors `w_i` be a multiplet of the type of `φ⁻` with arbitrary matrices
`X^{ab}`. If matrices `Y_s^{ab}` with `Y_0 = X` solve the equations of `IsZeroModeFamily`, as operators on rows of
numbers from the right, then `(u_s^{ab})₍ₛ₎ w_i = ∑_j (Y_s^{ab})_{ij} w_j` for all `s`. -/
theorem IsLeftMultiplet.act_gen_of_isZeroModeFamily {ι : Type*} [Fintype ι] {X : I → I → Matrix ι ι R} {w : ι → M}
    (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (hε₃ : IsUnit ε₃)
    {Y : ℕ → I → I → Matrix ι ι R} (h0 : Y 0 = X)
    (hY : IsZeroModeFamily ε₁ ε₃ e fun s a b => (Y s a b).vecMulLinear) (s : ℕ) (a b : I) (i : ι) :
    act (R := R) s (gen ε₁ ε₃ c s a b) (w i) = ∑ j, Y s a b i j • w j := by
  classical
  have h1 := h.isLeftSpace.act_gen_comm hε hε₃ hY (φ := Fintype.linearCombination R w) (fun x => ?_)
    (fun a b x => map_linearCombination_of_matrix (fun j => ?_) x) s a b (Pi.single i 1)
  · rwa [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, Fintype.linearCombination_apply_single, one_smul,
      Fintype.linearCombination_apply] at h1
  · rw [Fintype.linearCombination_apply]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [h0]
    exact h.charge a b j

/-! ### The conjugation, and spaces of the type of `φ⁺` -/

/-- **The conjugation and the modes of the generators.** The mode `(u_s^{ab})₍ₙ₎` is a combination of the modes of the
images of the generators under the conjugation:

`(u_s^{ab})₍ₙ₎ = (-1)ˢ⁺¹ ∑_{j+r=s} (-ε₃)ʲ C(ε₁c - (r + 1), j) n(n-1)⋯(n-j+1) (conj u_r^{ba})₍ₙ₋ⱼ₎`. -/
theorem MatW1Inf.act_gen_eq_sum_conj (s : ℕ) (a b : I) (n : ℤ) (x : M) : act (R := R) n (gen ε₁ ε₃ c s a b) x =
    (-1 : R) ^ (s + 1) • ∑ p ∈ antidiagonal s,
      ((-ε₃) ^ p.1 * genChoose (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1 * descPoch (n : R) p.1) •
        act (R := R) (n - p.1) (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c p.2 b a)) x := by
  have h1 : gen (I := I) ε₁ ε₃ c s a b = conjHom ε₁ ε₃ c (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c s a b)) :=
    (conjHom_conjHom _).symm
  rw [h1, conjHom_gen, conjFamily, map_smul, map_sum, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  have h2 := (isVertexHom_of_hom (conjHom (I := I) ε₁ ε₃ c)).map_iter_T p.1 (gen ε₁ ε₃ c p.2 b a)
  rw [map_smul, map_smul, LinearMap.smul_apply]
  refine (congrArg (fun v => _ • act (R := R) n v x) h2).trans
    ((congrArg _ (VertexModule.act_iter_T p.1 n _ x)).trans ?_)
  rw [smul_smul, neg_pow ε₃, ← invFact_mul_descPoch (n : R)]
  refine congrArg (· • _) ?_
  linear_combination (ε₃ ^ p.1 * genChoose (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1 * (-1) ^ p.1 * descPoch (n : R) p.1) *
    fact_mul_invFact (𝕜 := R) p.1

section Conjugation

variable {M' : Type*} [AddCommGroup M'] [Module R M'] [S : VertexModule R (MatW1Inf I R ε₁ ε₃ c) M'] {f : M →ₗ[R] M'}
  (hf : ∀ (n : ℤ) (v : MatW1Inf I R ε₁ ε₃ c) (x : M),
    act (R := R) n v (f x) = f (act (R := R) n (conjHom ε₁ ε₃ c v) x))
include hf

/-- The modes of weight one and a map that intertwines the actions up to the conjugation. -/
private theorem modeJ_map (a b : I) (n : ℤ) (x : M) :
    modeJ ε₁ ε₃ c M' a b n (f x) = -f (modeJ ε₁ ε₃ c M b a n x) := by
  rw [modeJ, hf, show conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b) = _ from conj_gen_zero a b, map_neg, LinearMap.neg_apply,
    map_neg, modeJ]

/-- The translation operator and a map that intertwines the actions up to the conjugation. -/
private theorem translationOp_map (x : M) :
    translationOp (I := I) ε₁ ε₂ ε₃ c M' (f x) = f (translationOp (I := I) ε₁ ε₂ ε₃ c M x) := by
  rw [translationOp, LinearMap.smul_apply, hf, show conjHom ε₁ ε₃ c (preStress ε₁ ε₃ c) = _ from conj_preStress,
    translationOp, LinearMap.smul_apply, map_smul]

/-- The operators `(u₁^{ab})₍₀₎` and a map that intertwines the actions up to the conjugation. -/
private theorem act_gen_one_map (a b : I) (x : M) :
    act (R := R) 0 (gen ε₁ ε₃ c 1 a b) (f x) = f (act (R := R) 0 (gen ε₁ ε₃ c 1 b a) x) := by
  rw [hf, show conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 1 a b) = _ from conj_gen_one a b, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, VertexModule.act_T, Int.cast_zero, neg_zero, zero_smul, smul_zero, add_zero]

/-- **From `φ⁺` to `φ⁻`.** Let `f` be a linear map between two modules with `a₍ₙ₎f(x) = f(conj(a)₍ₙ₎x)`. It maps spaces
of the type of `φ⁺` to spaces of the type of `φ⁻` with the same mass. -/
theorem IsRightSpace.map_conj (h : IsRightSpace (I := I) ε₁ ε₂ ε₃ c e F) :
    IsLeftSpace (I := I) ε₁ ε₂ ε₃ c e (F.map f) where
  positive a b n hn := by
    rintro _ ⟨x, hx, rfl⟩
    rw [modeJ_map hf, h.positive b a n hn x hx, map_zero, neg_zero]
  zeroMode_mem a b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [modeJ_map hf]
    exact neg_mem ⟨_, h.zeroMode_mem b a x hx, rfl⟩
  null a b hab := by
    rintro _ ⟨x, hx, rfl⟩
    rw [act_gen_one_map hf, h.null b a hab.symm x hx]
    simp only [modeJ_map hf, translationOp_map hf, map_neg, map_add, map_smul, map_sum, smul_neg, neg_neg]

/-- **From `φ⁻` to `φ⁺`.** Let `f` be a linear map between two modules with `a₍ₙ₎f(x) = f(conj(a)₍ₙ₎x)`. It maps spaces
of the type of `φ⁻` to spaces of the type of `φ⁺` with the same mass. -/
theorem IsLeftSpace.map_conj (h : IsLeftSpace (I := I) ε₁ ε₂ ε₃ c e F) :
    IsRightSpace (I := I) ε₁ ε₂ ε₃ c e (F.map f) where
  positive a b n hn := by
    rintro _ ⟨x, hx, rfl⟩
    rw [modeJ_map hf, h.positive b a n hn x hx, map_zero, neg_zero]
  zeroMode_mem a b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [modeJ_map hf]
    exact neg_mem ⟨_, h.zeroMode_mem b a x hx, rfl⟩
  null a b hab := by
    rintro _ ⟨x, hx, rfl⟩
    rw [act_gen_one_map hf, h.null b a hab.symm x hx]
    simp only [modeJ_map hf, translationOp_map hf, map_neg, map_add, map_smul, map_sum, smul_neg, neg_neg]

variable {ι : Type*} [Fintype ι] {X : I → I → Matrix ι ι R} {w : ι → M}

/-- **From multiplets of `φ⁺` to multiplets of `φ⁻`.** Let `f` be a linear map between two modules with
`a₍ₙ₎f(x) = f(conj(a)₍ₙ₎x)`. If the vectors `w_i` are a multiplet of `φ⁺` with the matrices `X^{ab}`, then the vectors
`f(w_i)` are a multiplet of `φ⁻` with the same mass and the matrices `(X^{ba})ᵗ`. -/
theorem IsRightMultiplet.map_conj (h : IsRightMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsLeftMultiplet ε₁ ε₂ ε₃ c e (fun a b => (X b a).transpose) fun i => f (w i) where
  positive a b n hn i := by rw [modeJ_map hf, h.positive b a n hn, map_zero, neg_zero]
  charge a b i := by
    simp only [modeJ_map hf, h.charge, map_neg, neg_neg, map_sum, map_smul, Matrix.transpose_apply]
  null a b hab i := by
    rw [act_gen_one_map hf, h.null b a hab.symm]
    simp only [modeJ_map hf, translationOp_map hf, map_neg, map_add, map_smul, map_sum, smul_neg, neg_neg]

/-- **From multiplets of `φ⁻` to multiplets of `φ⁺`.** Let `f` be a linear map between two modules with
`a₍ₙ₎f(x) = f(conj(a)₍ₙ₎x)`. If the vectors `w_i` are a multiplet of `φ⁻` with the matrices `X^{ab}`, then the vectors
`f(w_i)` are a multiplet of `φ⁺` with the same mass and the matrices `(X^{ba})ᵗ`. -/
theorem IsLeftMultiplet.map_conj (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) :
    IsRightMultiplet ε₁ ε₂ ε₃ c e (fun a b => (X b a).transpose) fun i => f (w i) where
  positive a b n hn i := by rw [modeJ_map hf, h.positive b a n hn, map_zero, neg_zero]
  charge a b i := by
    simp only [modeJ_map hf, h.charge, map_sum, map_smul, Matrix.transpose_apply]
  null a b hab i := by
    rw [act_gen_one_map hf, h.null b a hab.symm]
    simp only [modeJ_map hf, translationOp_map hf, map_neg, map_add, map_smul, map_sum, smul_neg, neg_neg]

end Conjugation

/-- **A multiplet of `φ⁺` is a multiplet of `φ⁻` in the conjugate module**, on which a vector `a` of the algebra acts as
its image under the conjugation. The mass is the same, and the matrices are `(X^{ba})ᵗ`. -/
theorem IsRightMultiplet.conj {ι : Type*} [Fintype ι] {X : I → I → Matrix ι ι R} {w : ι → M}
    (h : IsRightMultiplet ε₁ ε₂ ε₃ c e X w) : letI := VertexModule.comap (M := M) (conjHom (I := I) ε₁ ε₃ c)
    IsLeftMultiplet ε₁ ε₂ ε₃ c e (fun a b => (X b a).transpose) w :=
  h.map_conj (S := VertexModule.comap (conjHom ε₁ ε₃ c)) (f := LinearMap.id) fun _ _ _ => rfl

namespace IsRightSpace

variable (h : IsRightSpace (I := I) ε₁ ε₂ ε₃ c e F)
include h

/-- **A space of the type of `φ⁺` is one of the type of `φ⁻` for the conjugate module**, on which a vector `a` of the
algebra acts as its image under the conjugation. -/
theorem conj : letI := VertexModule.comap (M := M) (conjHom (I := I) ε₁ ε₃ c)
    IsLeftSpace (I := I) ε₁ ε₂ ε₃ c e F := by
  have h1 := h.map_conj (S := VertexModule.comap (conjHom ε₁ ε₃ c)) (f := LinearMap.id) fun _ _ _ => rfl
  rwa [Submodule.map_id] at h1

variable (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (hε₃ : IsUnit ε₃) (s : ℕ) (a b : I)
include hε hε₃

/-- **The modes that lower the energy vanish**: `(u_s^{ab})₍ₙ₎x = 0` for `n > s`, all `a`, `b` and all vectors `x` of a
space of the type of `φ⁺`. -/
theorem act_gen_eq_zero {n : ℤ} (hn : (s : ℤ) < n) {x : M} (hx : x ∈ F) :
    act (R := R) n (gen ε₁ ε₃ c s a b) x = 0 := by
  rw [act_gen_eq_sum_conj, Finset.sum_eq_zero fun p hp => ?_, smul_zero]
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := h.conj
  let := VertexModule.comap (M := M) (conjHom (I := I) ε₁ ε₃ c)
  exact (congrArg _ (h1.act_gen_eq_zero hε hε₃ p.2 b a (n := n - p.1) (by omega) hx)).trans (smul_zero _)

/-- **The zero modes preserve the space**: `(u_s^{ab})₍ₛ₎` maps a space of the type of `φ⁺` to itself. -/
theorem act_gen_mem {x : M} (hx : x ∈ F) : act (R := R) s (gen ε₁ ε₃ c s a b) x ∈ F := by
  rw [act_gen_eq_sum_conj]
  refine F.smul_mem _ (sum_mem fun p hp => F.smul_mem _ ?_)
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [show (s : ℤ) - p.1 = p.2 by omega]
  have h1 := h.conj
  let := VertexModule.comap (M := M) (conjHom (I := I) ε₁ ε₃ c)
  exact h1.act_gen_mem hε hε₃ p.2 b a hx

omit h hε hε₃ in
/-- The zero modes of the images of the generators of weight one under the conjugation. -/
private theorem act_conj_gen_zero (a b : I) (x : M) :
    act (R := R) 0 (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b)) x = -modeJ ε₁ ε₃ c M b a 0 x := by
  rw [show conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b) = _ from conj_gen_zero a b, map_neg, LinearMap.neg_apply, modeJ]

/-- The zero modes of the images of the generators under the conjugation preserve the space. -/
private theorem act_conj_mem {x : M} (hx : x ∈ F) :
    act (R := R) s (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c s a b)) x ∈ F := by
  have h1 := h.conj
  let := VertexModule.comap (M := M) (conjHom (I := I) ε₁ ε₃ c)
  exact h1.act_gen_mem hε hε₃ s a b hx

/-- The zero mode `U_s^{ab} = (u_s^{ab})₍ₛ₎` as an operator on a space of the type of `φ⁺`. -/
def zeroMode : Module.End R F :=
  (act (R := R) s (gen ε₁ ε₃ c s a b)).restrict fun _ hx => h.act_gen_mem hε hε₃ s a b hx

/-- The values of the operators `zeroMode`, as vectors of the module. -/
theorem coe_zeroMode (x : F) :
    (h.zeroMode hε hε₃ s a b x : M) = act (R := R) s (gen ε₁ ε₃ c s a b) (x : M) := rfl

/-- **Two spaces of the type of `φ⁺` with the same zero modes of weight one.** Let `F` and `F'` be spaces of the type of
`φ⁺` with the same mass, in modules with the same parameters `ε₁`, `ε₃`, `c`. A linear map from `F` to `F'` that
commutes with the zero modes of weight one commutes with the zero modes of the generators of all weights. -/
theorem zeroMode_comm {M' : Type*} [AddCommGroup M'] [Module R M'] [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M']
    {F' : Submodule R M'} (h' : IsRightSpace (I := I) ε₁ ε₂ ε₃ c e F') {φ : F →ₗ[R] F'}
    (h0 : ∀ a b x, h'.zeroMode hε hε₃ 0 a b (φ x) = φ (h.zeroMode hε hε₃ 0 a b x)) (x : F) :
    h'.zeroMode hε hε₃ s a b (φ x) = φ (h.zeroMode hε hε₃ s a b x) := by
  -- the statement for the conjugate modules
  have key (r : ℕ) (a b : I) (x : F) : act (R := R) r (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c r a b)) (φ x : M') =
      φ ⟨act (R := R) r (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c r a b)) x, h.act_conj_mem hε hε₃ r a b x.2⟩ := by
    have h1 := h.conj
    have h2 := h'.conj
    have h3 (a b : I) (x : F) : act (R := R) 0 (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b)) (φ x : M') =
        φ ⟨act (R := R) 0 (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c 0 a b)) x, h.act_conj_mem hε hε₃ 0 a b x.2⟩ := by
      have h4 : -(h'.zeroMode hε hε₃ 0 b a (φ x)) = φ (-(h.zeroMode hε hε₃ 0 b a x)) := by rw [h0, map_neg]
      refine (act_conj_gen_zero a b (φ x : M')).trans ((congrArg Subtype.val h4).trans ?_)
      exact congrArg (fun y => (φ y : M')) (Subtype.ext (act_conj_gen_zero a b (x : M)).symm)
    let := VertexModule.comap (M := M) (conjHom (I := I) ε₁ ε₃ c)
    let := VertexModule.comap (M := M') (conjHom (I := I) ε₁ ε₃ c)
    exact congrArg Subtype.val (h1.zeroMode_comm hε hε₃ h2 (φ := φ) (fun a b x => Subtype.ext (h3 a b x)) r a b x)
  have h4 : h.zeroMode hε hε₃ s a b x = (-1 : R) ^ (s + 1) •
      ∑ p ∈ antidiagonal s, ((-ε₃) ^ p.1 * genChoose (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1 * descPoch ((s : ℤ) : R) p.1) •
        ⟨act (R := R) p.2 (conjHom ε₁ ε₃ c (gen ε₁ ε₃ c p.2 b a)) x, h.act_conj_mem hε hε₃ p.2 b a x.2⟩ := by
    refine Subtype.ext ((act_gen_eq_sum_conj s a b s (x : M)).trans ?_)
    rw [Submodule.coe_smul, Submodule.coe_sum]
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [show (s : ℤ) - p.1 = p.2 by omega]
    rfl
  refine Subtype.ext ((act_gen_eq_sum_conj s a b s (φ x : M')).trans ?_)
  rw [h4, map_smul, map_sum, Submodule.coe_smul, Submodule.coe_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [show (s : ℤ) - p.1 = p.2 by omega, map_smul, Submodule.coe_smul, key]

end IsRightSpace

end RectangularW
