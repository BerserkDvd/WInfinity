module

public import VertexAlgebraTools.OperatorProducts.ConformalWeights

import VertexAlgebraTools.Basic.SuperLowPoles
import Mathlib.Tactic.Ring

/-!
# Products of vectors of given conformal weight

Let `D` be a list of linear operator products with weights `w` (`LinearOPE.Weight`). The energy operator satisfies

    E(x₍ₙ₎y) = (Ex)₍ₙ₎y + x₍ₙ₎(Ey) - s(n+1) x₍ₙ₎y,

where `s` is the weight of the translation operator (`energy_prod`). For a word `x` this follows from the iterate
formula by induction on the length. So the product `x₍ₙ₎y` of vectors of the weights `a` and `b` has the weight
`a + b - s(n+1)` (`prod_mem_wtSpace`), and it vanishes if this number is negative (`prod_eq_zero_of_lt`). A homomorphism
that preserves the weights of the generators preserves all weights (`hom_energy`). If the weights of all generators are
integers, then so are all weights (`wtSpace_odd`).

*Conformal vectors.* Let `ω` be an even vector of a vertex superalgebra that is the image of `Voa D`. The conditions
`ω₍₀₎ = T` and `ω₍₁₎v = hv` for the vectors `v` of the conformal weight `h` can be checked on the images of the
generators (`zeroMode_eq_T`, and `two_oneMode_eq_energy` for weights in units of `1/2`), because `ω₍₀₎` is a derivation
of all products.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### Weights of products -/

namespace LinearOPE.Weight

section Energy

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} (w : Weight D)

omit [Algebra ℚ R] in
/-- The generator `a` has the energy `w.wt a`. -/
theorem energy_gen (a : G) : w.energy (Voa.gen D a) = (w.wt a : R) • Voa.gen D a := by
  have h := w.energy_op a (-1) (Voa.vac D)
  rw [w.energy_vac, map_zero, add_zero] at h
  have e : ((w.deg a (-1) : ℤ) : R) = (w.wt a : R) := by simp [deg]
  rw [e] at h
  exact h

/-- The energy operator on the product of a word and a vector. -/
private theorem energy_prod_word (l : List (G × ℤ)) : ∀ (n : ℤ) (y : D.Voa),
    w.energy (prod (𝕜 := R) n (Voa.word D l) y) =
      ((wordDeg w.deg l - w.scale * (n + 1) : ℤ) : R) • prod (𝕜 := R) n (Voa.word D l) y +
        prod (𝕜 := R) n (Voa.word D l) (w.energy y) := by
  induction l with
  | nil =>
    intro n y
    rw [Voa.word_nil, wordDeg_nil, ← Voa.vac_eq]
    by_cases h : n = -1
    · subst h
      rw [vac_neg_one, vac_neg_one]
      simp
    · rw [vac_prod_ne _ _ h, vac_prod_ne _ _ h]
      simp
  | cons c l ih =>
    intro n y
    obtain ⟨a, m⟩ := c
    set x := Voa.word D l with hx
    have hg : ∀ (k : ℤ) (v : D.Voa), w.energy (prod (𝕜 := R) k (Voa.gen D a) v) =
        ((w.deg a k : ℤ) : R) • prod (𝕜 := R) k (Voa.gen D a) v + prod (𝕜 := R) k (Voa.gen D a) (w.energy v) :=
      fun k v => by rw [Voa.prod_gen, Voa.prod_gen, w.energy_op]
    have ha := (gen_hasOPE D).homog a
    have hx' : proj (𝕜 := R) (Voa.wordPar D l) x = x := Voa.word_homog D l
    -- the terms of the iterate formula vanish for large indices
    obtain ⟨N₁, h₁⟩ := truncation (𝕜 := R) x y
    obtain ⟨N₂, h₂⟩ := truncation (𝕜 := R) (Voa.gen D a) y
    obtain ⟨N₃, h₃⟩ := truncation (𝕜 := R) x (w.energy y)
    obtain ⟨N₄, h₄⟩ := truncation (𝕜 := R) (Voa.gen D a) (w.energy y)
    let N : ℕ := (max N₁ N₃) + (-n).toNat + max N₂ N₄
    have hN : ∀ j : ℕ, N ≤ j → (N₁ : ℤ) ≤ n + j ∧ (N₂ : ℤ) ≤ j ∧ (N₃ : ℤ) ≤ n + j ∧ (N₄ : ℤ) ≤ j := fun j hj => by
      have h := Int.self_le_toNat (-n)
      have h5 : max N₁ N₃ + (-n).toNat + max N₂ N₄ ≤ j := hj
      omega
    have key : ∀ (z : D.Voa), (∀ j : ℕ, N ≤ j → prod (𝕜 := R) (n + j) x z = 0 ∧
        prod (𝕜 := R) (j : ℤ) (Voa.gen D a) z = 0) → prod (𝕜 := R) n (prod (𝕜 := R) m (Voa.gen D a) x) z =
          ∑ j ∈ Finset.range N, ((-1 : R) ^ j * genChoose (m : R) j) •
            (prod (𝕜 := R) (m - j) (Voa.gen D a) (prod (𝕜 := R) (n + j) x z) -
              (intSign R m * Parity.koszulSign R (D.par a) (Voa.wordPar D l)) •
                prod (𝕜 := R) (n + m - j) x (prod (𝕜 := R) (j : ℤ) (Voa.gen D a) z)) := fun z hz => by
      rw [borcherds_iterate (𝕜 := R) z m n ha hx']
      exact finiteSum_eq_sum_range fun j hj => by
        rw [(hz j hj).1, (hz j hj).2, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
    rw [Voa.word_cons, ← Voa.prod_gen, ← hx, wordDeg_cons,
      key y fun j hj => ⟨h₁ _ (hN j hj).1, h₂ _ (hN j hj).2.1⟩,
      key (w.energy y) fun j hj => ⟨h₃ _ (hN j hj).2.2.1, h₄ _ (hN j hj).2.2.2⟩, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_sub, map_smul, hg, ih, ih, hg]
    simp only [map_add, map_smul, deg]
    push_cast
    module

/-- **The energy operator on a product** `x₍ₙ₎y`. -/
theorem energy_prod (n : ℤ) (x y : D.Voa) : w.energy (prod (𝕜 := R) n x y) =
    prod (𝕜 := R) n (w.energy x) y + prod (𝕜 := R) n x (w.energy y) -
      ((w.scale * (n + 1) : ℤ) : R) • prod (𝕜 := R) n x y := by
  have hx : x ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ c ∈ l, c.2 < 0) ∧ v = Voa.word D l} :=
    Voa.span_word D ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, -, rfl⟩ := hx
    rw [energy_prod_word, energy_word, map_smul, LinearMap.smul_apply]
    push_cast
    module
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    module
  | smul c x _ hx =>
    simp only [map_smul, LinearMap.smul_apply, hx]
    module

/-- A homomorphism that preserves the weights of the generators commutes with the energy operators. -/
theorem hom_energy {G' : Type*} {D' : LinearOPE R G'} {w' : Weight D'} (f : VertexAlgHom R D.Voa D'.Voa)
    (hs : w.scale = w'.scale) (hf : ∀ a, w'.energy (f (Voa.gen D a)) = (w.wt a : R) • f (Voa.gen D a))
    (x : D.Voa) : w'.energy (f x) = f (w.energy x) := by
  refine Voa.linearMap_ext (f := w'.energy ∘ₗ f.toLinearMap) (g := f.toLinearMap ∘ₗ w.energy) ?_
    (fun a m v _ hv => ?_) x
  · change w'.energy (f (vac (𝕜 := R))) = f (w.energy (Voa.vac D))
    rw [f.map_vac, w.energy_vac, map_zero]
    exact w'.energy_vac
  · change w'.energy (f v) = f (w.energy v) at hv
    change w'.energy (f (Voa.op D a m v)) = f (w.energy (Voa.op D a m v))
    rw [← Voa.prod_gen, f.map_prod, energy_prod, hf, hv, energy_prod, w.energy_gen, map_sub, map_add, f.map_prod,
      f.map_prod, map_smul f, map_smul f, f.map_prod, hs]

end Energy

section Spaces

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} (w : Weight D)

/-- **The weight of a product**: `x₍ₙ₎y` has the weight `a + b - s(n+1)`, also if this integer is negative. -/
theorem prod_mem_eigenspace {a b n : ℤ} {x y : D.Voa} (hx : x ∈ Module.End.eigenspace w.energy (a : R))
    (hy : y ∈ Module.End.eigenspace w.energy (b : R)) :
    prod (𝕜 := R) n x y ∈ Module.End.eigenspace w.energy ((a + b - w.scale * (n + 1) : ℤ) : R) := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [energy_prod, hx, hy]
  simp only [map_smul, LinearMap.smul_apply]
  push_cast
  module

/-- **The weight of a product**: `x₍ₙ₎y` has the weight `a + b - s(n+1)`. -/
theorem prod_mem_wtSpace {a b c : ℕ} {n : ℤ} {x y : D.Voa} (hx : x ∈ w.wtSpace a) (hy : y ∈ w.wtSpace b)
    (hc : (c : ℤ) = a + b - w.scale * (n + 1)) : prod (𝕜 := R) n x y ∈ w.wtSpace c := by
  rw [← eigenspace_intCast] at hx hy ⊢
  exact hc ▸ w.prod_mem_eigenspace hx hy

/-- A product whose weight would be negative vanishes. -/
theorem prod_eq_zero_of_lt {a b : ℕ} {n : ℤ} {x y : D.Voa} (hx : x ∈ w.wtSpace a) (hy : y ∈ w.wtSpace b)
    (hc : (a : ℤ) + b < w.scale * (n + 1)) : prod (𝕜 := R) n x y = 0 := by
  rw [← eigenspace_intCast] at hx hy
  have h := w.prod_mem_eigenspace (n := n) hx hy
  rwa [w.eigenspace_eq_bot_of_neg (sub_neg_of_lt hc), Submodule.mem_bot] at h

/-- The vacuum has the weight zero. -/
theorem vac_mem_wtSpace : vac (𝕜 := R) ∈ w.wtSpace 0 := by
  rw [mem_wtSpace, Nat.cast_zero, zero_smul]
  exact w.energy_vac

variable {w} in
/-- If the conformal weights of all generators are integers, there are no vectors of half-integral weight. (Weights are
counted in units of `1/2`.) -/
theorem wtSpace_odd (hs : w.scale = 2) (hw : ∀ a, 2 ∣ w.wt a) (n : ℕ) : w.wtSpace (2 * n + 1) = ⊥ := by
  rw [wtSpace_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨l, ⟨-, hl⟩, -⟩
  have h : 2 ∣ wordDeg w.deg l := List.dvd_sum fun m hm => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
    obtain ⟨b, hb⟩ := hw x.1
    exact ⟨b - (x.2 + 1), by rw [deg, hs, hb]; push_cast; ring⟩
  omega

end Spaces

end LinearOPE.Weight

/-! ### Vectors that act on the generators as a conformal vector -/

section Modes

variable {R G W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
  {D : LinearOPE R G} {f : VertexAlgHom R D.Voa W} {ω : W} (hω : proj (𝕜 := R) Parity.even ω = ω)
  (h0 : ∀ a, prod (𝕜 := R) 0 ω (f (Voa.gen D a)) = T (𝕜 := R) (f (Voa.gen D a)))

include hω h0

/-- Let `W` be the image of the vertex superalgebra of a list of linear operator products under a homomorphism `f`. If
the zero mode of an even vector `ω` acts on the images of the generators as the translation operator, then it is the
translation operator. -/
theorem zeroMode_eq_T (hf : Function.Surjective f) (w : W) : prod (𝕜 := R) 0 ω w = T (𝕜 := R) w := by
  obtain ⟨v, rfl⟩ := hf w
  refine Voa.linearMap_ext (f := prod (𝕜 := R) 0 ω ∘ₗ f.toLinearMap) (g := T (𝕜 := R) ∘ₗ f.toLinearMap) ?_
    (fun a m v _ hv => ?_) v
  · change prod (𝕜 := R) 0 ω (f (vac (𝕜 := R))) = T (𝕜 := R) (f (vac (𝕜 := R)))
    rw [f.map_vac, prod_vac_nonneg _ _ le_rfl, T_vac]
  · change prod (𝕜 := R) 0 ω (f v) = T (𝕜 := R) (f v) at hv
    change prod (𝕜 := R) 0 ω (f (Voa.op D a m v)) = T (𝕜 := R) (f (Voa.op D a m v))
    rw [← Voa.prod_gen, f.map_prod, VertexAlgebraTools.even_deriv hω, h0, hv, T_prod]

/-- Let the generators have conformal weights in units of `1/2`. If the zero mode of an even vector `ω` acts on the
images of the generators as the translation operator, and if `ω₍₁₎` multiplies them with their conformal weights, then
`ω₍₁₎` is the operator of the conformal weight. (The operator `energy` gives the weight in units of `1/2`.) -/
theorem two_oneMode_eq_energy (w : Weight D) (hs : w.scale = 2)
    (h1 : ∀ a, (2 : R) • prod (𝕜 := R) 1 ω (f (Voa.gen D a)) = (w.wt a : R) • f (Voa.gen D a)) (v : D.Voa) :
    (2 : R) • prod (𝕜 := R) 1 ω (f v) = f (w.energy v) := by
  refine Voa.linearMap_ext (f := (2 : R) • prod (𝕜 := R) 1 ω ∘ₗ f.toLinearMap) (g := f.toLinearMap ∘ₗ w.energy) ?_
    (fun a m v _ hv => ?_) v
  · change (2 : R) • prod (𝕜 := R) 1 ω (f (vac (𝕜 := R))) = f (w.energy (Voa.vac D))
    rw [f.map_vac, prod_vac_nonneg _ _ zero_le_one, smul_zero, w.energy_vac, map_zero]
  · change (2 : R) • prod (𝕜 := R) 1 ω (f v) = f (w.energy v) at hv
    change (2 : R) • prod (𝕜 := R) 1 ω (f (Voa.op D a m v)) = f (w.energy (Voa.op D a m v))
    -- the commutator `[ω₍₁₎, φ₍ₘ₎] = (∂φ)₍ₘ₊₁₎ + (ω₍₁₎φ)₍ₘ₎` for the image `φ` of a generator
    have hφ : proj (𝕜 := R) (D.par a) (f (Voa.gen D a)) = f (Voa.gen D a) := by rw [← f.map_proj, Voa.gen_homog]
    have h := borcherds_comm (𝕜 := R) (f v) 1 m hω hφ
    rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [Int.cast_one, ← Nat.cast_one, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        zero_smul], Parity.koszulSign_even_left, one_smul, sub_eq_iff_eq_add] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      genChoose_zero_right, genChoose_one_right, one_smul, sub_zero, h0, prod_T_left, Int.cast_one,
      add_sub_cancel_left] at h
    have h2 : (2 : R) • prod (𝕜 := R) m (prod (𝕜 := R) 1 ω (f (Voa.gen D a))) (f v) =
        (w.wt a : R) • prod (𝕜 := R) m (f (Voa.gen D a)) (f v) := by
      rw [← LinearMap.smul_apply, ← map_smul, h1, map_smul, LinearMap.smul_apply]
    rw [w.energy_op, ← Voa.prod_gen, ← Voa.prod_gen, f.map_prod, h, map_add, map_smul, f.map_prod, f.map_prod, ← hv,
      Weight.deg, hs, smul_add, smul_add, h2, map_smul]
    push_cast
    module

end Modes

end VertexAlgebraTools
