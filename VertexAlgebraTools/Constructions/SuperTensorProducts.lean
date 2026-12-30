module

public import VertexAlgebraTools.Basic.Locality
public import VertexAlgebraTools.Basic.Homomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor products of vertex superalgebras

Let `V` and `W` be vertex superalgebras over the same commutative `ℚ`-algebra `𝕜`. This file defines a vertex
superalgebra on the tensor product `V ⊗ W` over `𝕜` (`instVertexSuperAlgebraTensor`). The vacuum is `|0⟩ ⊗ |0⟩`, the
translation operator is `T ⊗ 1 + 1 ⊗ T` (`tensorT`), and the parity of `a ⊗ b` is the sum `|a| + |b|` of the parities of
`a` and `b` (`tensorProj`). If `b` and `c` are even or odd, the products are

    (a ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d,   r ∈ ℤ.

Only finitely many terms are not zero.

* `tensorProdTerm`: one term of this sum, for arbitrary `a`, `b`, `c`, `d`; here `b` and `c` are decomposed into their
  even and odd parts. If `b` and `c` are even or odd, it is the term above, with the sign (`tensorProdTerm_homog`).
* `tensorProdPure`: the sum of the terms. It can be computed over every interval of integers `r` outside of which the
  terms vanish (`tensorProdPure_eq_sum_Icc`).
* `tensorProd`: the bilinear extension of the products to `V ⊗ W`.

*Proof.* All axioms except the Borcherds identity are checked on pure tensors. For locality let `a₁`, `a₂` be local of
order `N₁`, that is, `(z-w)^{N₁} [Y(a₁,z), Y(a₂,w)] = 0`, and let `b₁`, `b₂` be local of order `N₂`. Then `a₁ ⊗ b₁` and
`a₂ ⊗ b₂` are local of order `N₁ + N₂`: the factor `(z-w)^{N₁}` is used for `V`, and the factor `(z-w)^{N₂}` for `W`. A
general vector is a finite sum of pure tensors of even or odd vectors. The Borcherds identity follows from locality
(`ofLocality` in `VertexAlgebraTools.Basic.Locality`).

The modules `V` and `W` need not be free or graded. If they are vertex algebras, then so is `V ⊗ W`; this is in
`VertexAlgebraTools.Constructions.TensorProducts`. The homomorphisms from `V` and `W` to `V ⊗ W` and the conformal
vector of the tensor product are in `VertexAlgebraTools.Constructions.SuperTensorInclusions`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open scoped Polynomial

namespace VertexAlgebraTools

section TensorProductVA

variable {𝕜 : Type*} {V W : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]

/-- The projections of `V ⊗ W` to its even and its odd part. The even part is `V₀ ⊗ W₀ ⊕ V₁ ⊗ W₁`, and the odd part is
`V₀ ⊗ W₁ ⊕ V₁ ⊗ W₀`. Here `V₀` and `V₁` are the even and the odd part of `V`, and `W₀` and `W₁` those of `W`. -/
def tensorProj (p : Parity) : (V ⊗[𝕜] W) →ₗ[𝕜] (V ⊗[𝕜] W) :=
  match p with
  | Parity.even =>
    TensorProduct.map (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even)
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even) +
    TensorProduct.map (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd)
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd)
  | Parity.odd =>
    TensorProduct.map (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even)
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd) +
    TensorProduct.map (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd)
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even)

@[simp]
theorem tensorProj_even_tmul (a : V) (b : W) :
    tensorProj (𝕜 := 𝕜) Parity.even (a ⊗ₜ[𝕜] b) =
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a) ⊗ₜ[𝕜]
        (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) +
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) ⊗ₜ[𝕜]
        (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) := rfl

@[simp]
theorem tensorProj_odd_tmul (a : V) (b : W) :
    tensorProj (𝕜 := 𝕜) Parity.odd (a ⊗ₜ[𝕜] b) =
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a) ⊗ₜ[𝕜]
        (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) +
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) ⊗ₜ[𝕜]
        (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) := rfl

theorem tensorProj_tmul_homog {p q : Parity} {a : V} {b : W}
    (ha : VertexSuperAlgebra.proj (𝕜 := 𝕜) p a = a)
    (hb : VertexSuperAlgebra.proj (𝕜 := 𝕜) q b = b) :
    tensorProj (𝕜 := 𝕜) (p + q) (a ⊗ₜ[𝕜] b) = a ⊗ₜ[𝕜] b := by
  cases p <;> cases q
  · have ha' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.odd) (by decide) ha
    simp [ha, hb, ha']
  · have ha' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.odd) (by decide) ha
    have hb' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.even) (by decide) hb
    simp [ha, hb, ha', hb']
  · have ha' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.even) (by decide) ha
    have hb' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.odd) (by decide) hb
    simp [ha, hb, ha', hb']
  · have ha' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.even) (by decide) ha
    simp [ha, hb, ha']

/-- The translation operator `T ⊗ 1 + 1 ⊗ T` on `V ⊗ W`. -/
def tensorT : (V ⊗[𝕜] W) →ₗ[𝕜] (V ⊗[𝕜] W) :=
  TensorProduct.map (VertexSuperAlgebra.T (𝕜 := 𝕜)) LinearMap.id +
    TensorProduct.map LinearMap.id (VertexSuperAlgebra.T (𝕜 := 𝕜))

@[simp]
theorem tensorT_tmul (a : V) (b : W) :
    tensorT (𝕜 := 𝕜) (a ⊗ₜ[𝕜] b) =
      (VertexSuperAlgebra.T (𝕜 := 𝕜) a) ⊗ₜ[𝕜] b + a ⊗ₜ[𝕜] (VertexSuperAlgebra.T (𝕜 := 𝕜) b) := rfl

/-- The term with the index `r` in the product `(a ⊗ b)₍ₙ₎(c ⊗ d)` on `V ⊗ W`. Let `b₀` and `c₀` be the even parts of
`b` and `c`, and let `b₁` and `c₁` be their odd parts. The term is
`a₍ᵣ₎c₀ ⊗ b₍ₙ₋₁₋ᵣ₎d + a₍ᵣ₎c₁ ⊗ (b₀ - b₁)₍ₙ₋₁₋ᵣ₎d`. For even or odd `b` and `c` it is
`(-1)^{|b||c|} a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d` (`tensorProdTerm_homog`). -/
def tensorProdTerm (n r : ℤ) (a : V) (b : W) (c : V) (d : W) : V ⊗[𝕜] W :=
  (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c)) ⊗ₜ[𝕜]
    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - r) b d) +
  (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c)) ⊗ₜ[𝕜]
    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - r)
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b -
        VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) d)

/-- The product `(a ⊗ b)₍ₙ₎(c ⊗ d)` of two pure tensors in `V ⊗ W`: the sum of the terms `tensorProdTerm n r a b c d`
over all integers `r`, of which only finitely many are not zero. For even or odd `b` and `c` it is
`(-1)^{|b||c|} ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d`. -/
def tensorProdPure (n : ℤ) (a : V) (b : W) (c : V) (d : W) : V ⊗[𝕜] W :=
  let N1e := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c))
  let N1o := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c))
  let N2e := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) d)
  let N2o := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) d)
  let A : ℤ := n - 1 - (max N2e N2o : ℤ)
  let B : ℤ := (max N1e N1o : ℤ)
  ∑ r ∈ Finset.Icc A B, tensorProdTerm (𝕜 := 𝕜) n r a b c d

theorem tensorProdTerm_eq_zero_of_left (n r : ℤ) (a : V) (b : W) (c : V) (d : W)
    (he : VertexSuperAlgebra.prod (𝕜 := 𝕜) r a (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c) = 0)
    (ho : VertexSuperAlgebra.prod (𝕜 := 𝕜) r a (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c) = 0) :
    tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0 := by
  simp [tensorProdTerm, he, ho]

theorem tensorProdTerm_eq_zero_of_right (n r : ℤ) (a : V) (b : W) (c : V) (d : W)
    (he : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - r)
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) d = 0)
    (ho : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - r)
      (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) d = 0) :
    tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0 := by
  have hb1 : VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - r) b d = 0 := by
    rw [← VertexSuperAlgebra.proj_add (𝕜 := 𝕜) b, map_add, LinearMap.add_apply, he, ho, add_zero]
  simp [tensorProdTerm, hb1, he, ho]

/-- The product of two pure tensors as a finite sum: if the terms `tensorProdTerm n r a b c d` vanish for `r < A` and
for `r > B`, then `tensorProdPure n a b c d` is the sum of the terms with `A ≤ r ≤ B`. -/
theorem tensorProdPure_eq_sum_Icc (n : ℤ) (a : V) (b : W) (c : V) (d : W) {A B : ℤ}
    (hA : ∀ r : ℤ, r < A → tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0)
    (hB : ∀ r : ℤ, B < r → tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0) :
    tensorProdPure (𝕜 := 𝕜) n a b c d =
      ∑ r ∈ Finset.Icc A B, tensorProdTerm (𝕜 := 𝕜) n r a b c d := by
  dsimp only [tensorProdPure]
  set N1e := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c))
  set N1o := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c))
  set N2e := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) d)
  set N2o := Classical.choose (VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) d)
  have h1e := Classical.choose_spec (VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c))
  have h1o := Classical.choose_spec (VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c))
  have h2e := Classical.choose_spec (VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) d)
  have h2o := Classical.choose_spec (VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) d)
  set A₀ : ℤ := n - 1 - (max N2e N2o : ℤ)
  set B₀ : ℤ := (max N1e N1o : ℤ)
  let A' := min A₀ A
  let B' := max B₀ B
  have h0A : ∀ r : ℤ, r < A₀ → tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0 := fun r hr =>
    tensorProdTerm_eq_zero_of_right n r a b c d (h2e _ (by omega)) (h2o _ (by omega))
  have h0B : ∀ r : ℤ, B₀ < r → tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0 := fun r hr =>
    tensorProdTerm_eq_zero_of_left n r a b c d (h1e _ (by omega)) (h1o _ (by omega))
  have hsub1 : ∑ r ∈ Finset.Icc A₀ B₀, tensorProdTerm (𝕜 := 𝕜) n r a b c d =
      ∑ r ∈ Finset.Icc A' B', tensorProdTerm (𝕜 := 𝕜) n r a b c d := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
    intro r _ hr
    simp only [Finset.mem_Icc, not_and_or, not_le] at hr
    rcases hr with hr | hr
    · exact h0A r hr
    · exact h0B r hr
  have hsub2 : ∑ r ∈ Finset.Icc A B, tensorProdTerm (𝕜 := 𝕜) n r a b c d =
      ∑ r ∈ Finset.Icc A' B', tensorProdTerm (𝕜 := 𝕜) n r a b c d := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
    intro r _ hr
    simp only [Finset.mem_Icc, not_and_or, not_le] at hr
    rcases hr with hr | hr
    · exact hA r hr
    · exact hB r hr
  exact hsub1.trans hsub2.symm

theorem tensorProdPure_exists_bounds (n : ℤ) (a : V) (b : W) (c : V) (d : W) :
    ∃ A B : ℤ, (∀ r : ℤ, r < A → tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0) ∧
      (∀ r : ℤ, B < r → tensorProdTerm (𝕜 := 𝕜) n r a b c d = 0) := by
  obtain ⟨N1e, h1e⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c)
  obtain ⟨N1o, h1o⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c)
  obtain ⟨N2e, h2e⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) d
  obtain ⟨N2o, h2o⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜)
    (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) d
  exact ⟨n - 1 - (max N2e N2o : ℤ), (max N1e N1o : ℤ),
    fun r hr => tensorProdTerm_eq_zero_of_right n r a b c d (h2e _ (by omega)) (h2o _ (by omega)),
    fun r hr => tensorProdTerm_eq_zero_of_left n r a b c d (h1e _ (by omega)) (h1o _ (by omega))⟩

/-- The product `x₍ₙ₎y` of two vectors of `V ⊗ W` for an integer `n`. It is bilinear in `x` and `y`, and for pure
tensors it is given by `tensorProdPure`. -/
def tensorProd (n : ℤ) : (V ⊗[𝕜] W) →ₗ[𝕜] (V ⊗[𝕜] W) →ₗ[𝕜] (V ⊗[𝕜] W) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            TensorProduct.lift
              { toFun := fun c =>
                  { toFun := fun d => tensorProdPure (𝕜 := 𝕜) n a b c d
                    map_add' := fun d₁ d₂ => by
                      obtain ⟨A₁, B₁, hA₁, hB₁⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c d₁
                      obtain ⟨A₂, B₂, hA₂, hB₂⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c d₂
                      let A := min A₁ A₂; let B := max B₁ B₂
                      have hadd : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r a b c (d₁ + d₂) =
                          tensorProdTerm (𝕜 := 𝕜) n r a b c d₁ +
                            tensorProdTerm (𝕜 := 𝕜) n r a b c d₂ := fun r => by
                        simp only [tensorProdTerm, map_add, TensorProduct.tmul_add]; abel
                      rw [tensorProdPure_eq_sum_Icc n a b c (d₁ + d₂) (A := A) (B := B)
                          (fun r hr => by rw [hadd, hA₁ r (by omega), hA₂ r (by omega), add_zero])
                          (fun r hr => by rw [hadd, hB₁ r (by omega), hB₂ r (by omega), add_zero]),
                        tensorProdPure_eq_sum_Icc n a b c d₁ (A := A) (B := B)
                          (fun r hr => hA₁ r (by omega)) (fun r hr => hB₁ r (by omega)),
                        tensorProdPure_eq_sum_Icc n a b c d₂ (A := A) (B := B)
                          (fun r hr => hA₂ r (by omega)) (fun r hr => hB₂ r (by omega)),
                        ← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun r _ => hadd r
                    map_smul' := fun s d => by
                      obtain ⟨A, B, hA, hB⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c d
                      have hsm : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r a b c (s • d) =
                          s • tensorProdTerm (𝕜 := 𝕜) n r a b c d := fun r => by
                        simp only [tensorProdTerm, map_smul, TensorProduct.tmul_smul, smul_add]
                      rw [RingHom.id_apply,
                        tensorProdPure_eq_sum_Icc n a b c (s • d) (A := A) (B := B)
                          (fun r hr => by rw [hsm, hA r hr, smul_zero])
                          (fun r hr => by rw [hsm, hB r hr, smul_zero]),
                        tensorProdPure_eq_sum_Icc n a b c d hA hB, Finset.smul_sum]
                      exact Finset.sum_congr rfl fun r _ => hsm r }
                map_add' := fun c₁ c₂ => by
                  ext d
                  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c₁ d
                  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c₂ d
                  let A := min A₁ A₂; let B := max B₁ B₂
                  have hadd : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r a b (c₁ + c₂) d =
                      tensorProdTerm (𝕜 := 𝕜) n r a b c₁ d +
                        tensorProdTerm (𝕜 := 𝕜) n r a b c₂ d := fun r => by
                    simp only [tensorProdTerm, map_add, TensorProduct.add_tmul]; abel
                  change tensorProdPure (𝕜 := 𝕜) n a b (c₁ + c₂) d =
                    tensorProdPure (𝕜 := 𝕜) n a b c₁ d + tensorProdPure (𝕜 := 𝕜) n a b c₂ d
                  rw [tensorProdPure_eq_sum_Icc n a b (c₁ + c₂) d (A := A) (B := B)
                      (fun r hr => by rw [hadd, hA₁ r (by omega), hA₂ r (by omega), add_zero])
                      (fun r hr => by rw [hadd, hB₁ r (by omega), hB₂ r (by omega), add_zero]),
                    tensorProdPure_eq_sum_Icc n a b c₁ d (A := A) (B := B)
                      (fun r hr => hA₁ r (by omega)) (fun r hr => hB₁ r (by omega)),
                    tensorProdPure_eq_sum_Icc n a b c₂ d (A := A) (B := B)
                      (fun r hr => hA₂ r (by omega)) (fun r hr => hB₂ r (by omega)),
                    ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun r _ => hadd r
                map_smul' := fun s c => by
                  ext d
                  obtain ⟨A, B, hA, hB⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c d
                  have hsm : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r a b (s • c) d =
                      s • tensorProdTerm (𝕜 := 𝕜) n r a b c d := fun r => by
                    simp only [tensorProdTerm, map_smul, TensorProduct.smul_tmul', smul_add]
                  change tensorProdPure (𝕜 := 𝕜) n a b (s • c) d =
                    s • tensorProdPure (𝕜 := 𝕜) n a b c d
                  rw [tensorProdPure_eq_sum_Icc n a b (s • c) d (A := A) (B := B)
                      (fun r hr => by rw [hsm, hA r hr, smul_zero])
                      (fun r hr => by rw [hsm, hB r hr, smul_zero]),
                    tensorProdPure_eq_sum_Icc n a b c d hA hB, Finset.smul_sum]
                  exact Finset.sum_congr rfl fun r _ => hsm r }
          map_add' := fun b₁ b₂ => by
            apply TensorProduct.ext'; intro c d
            obtain ⟨A₁, B₁, hA₁, hB₁⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b₁ c d
            obtain ⟨A₂, B₂, hA₂, hB₂⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b₂ c d
            let A := min A₁ A₂; let B := max B₁ B₂
            have hadd : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r a (b₁ + b₂) c d =
                tensorProdTerm (𝕜 := 𝕜) n r a b₁ c d +
                  tensorProdTerm (𝕜 := 𝕜) n r a b₂ c d := fun r => by
              simp only [tensorProdTerm, map_add, LinearMap.add_apply, TensorProduct.tmul_add]
              have hsub : VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b₁ +
                  VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b₂ -
                  (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b₁ +
                    VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b₂) =
                (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b₁ -
                  VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b₁) +
                (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b₂ -
                  VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b₂) := by abel
              rw [hsub, map_add, LinearMap.add_apply, TensorProduct.tmul_add]; abel
            change tensorProdPure (𝕜 := 𝕜) n a (b₁ + b₂) c d =
              tensorProdPure (𝕜 := 𝕜) n a b₁ c d + tensorProdPure (𝕜 := 𝕜) n a b₂ c d
            rw [tensorProdPure_eq_sum_Icc n a (b₁ + b₂) c d (A := A) (B := B)
                (fun r hr => by rw [hadd, hA₁ r (by omega), hA₂ r (by omega), add_zero])
                (fun r hr => by rw [hadd, hB₁ r (by omega), hB₂ r (by omega), add_zero]),
              tensorProdPure_eq_sum_Icc n a b₁ c d (A := A) (B := B)
                (fun r hr => hA₁ r (by omega)) (fun r hr => hB₁ r (by omega)),
              tensorProdPure_eq_sum_Icc n a b₂ c d (A := A) (B := B)
                (fun r hr => hA₂ r (by omega)) (fun r hr => hB₂ r (by omega)),
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => hadd r
          map_smul' := fun s b => by
            apply TensorProduct.ext'; intro c d
            obtain ⟨A, B, hA, hB⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c d
            have hsm : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r a (s • b) c d =
                s • tensorProdTerm (𝕜 := 𝕜) n r a b c d := fun r => by
              simp only [tensorProdTerm, map_smul, LinearMap.smul_apply, ← smul_sub,
                TensorProduct.tmul_smul, smul_add]
            change tensorProdPure (𝕜 := 𝕜) n a (s • b) c d =
              s • tensorProdPure (𝕜 := 𝕜) n a b c d
            rw [tensorProdPure_eq_sum_Icc n a (s • b) c d (A := A) (B := B)
                (fun r hr => by rw [hsm, hA r hr, smul_zero])
                (fun r hr => by rw [hsm, hB r hr, smul_zero]),
              tensorProdPure_eq_sum_Icc n a b c d hA hB, Finset.smul_sum]
            exact Finset.sum_congr rfl fun r _ => hsm r }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b; apply TensorProduct.ext'; intro c d
        obtain ⟨A₁, B₁, hA₁, hB₁⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a₁ b c d
        obtain ⟨A₂, B₂, hA₂, hB₂⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a₂ b c d
        let A := min A₁ A₂; let B := max B₁ B₂
        have hadd : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r (a₁ + a₂) b c d =
            tensorProdTerm (𝕜 := 𝕜) n r a₁ b c d +
              tensorProdTerm (𝕜 := 𝕜) n r a₂ b c d := fun r => by
          simp only [tensorProdTerm, map_add, LinearMap.add_apply, TensorProduct.add_tmul]; abel
        change tensorProdPure (𝕜 := 𝕜) n (a₁ + a₂) b c d =
          tensorProdPure (𝕜 := 𝕜) n a₁ b c d + tensorProdPure (𝕜 := 𝕜) n a₂ b c d
        rw [tensorProdPure_eq_sum_Icc n (a₁ + a₂) b c d (A := A) (B := B)
            (fun r hr => by rw [hadd, hA₁ r (by omega), hA₂ r (by omega), add_zero])
            (fun r hr => by rw [hadd, hB₁ r (by omega), hB₂ r (by omega), add_zero]),
          tensorProdPure_eq_sum_Icc n a₁ b c d (A := A) (B := B)
            (fun r hr => hA₁ r (by omega)) (fun r hr => hB₁ r (by omega)),
          tensorProdPure_eq_sum_Icc n a₂ b c d (A := A) (B := B)
            (fun r hr => hA₂ r (by omega)) (fun r hr => hB₂ r (by omega)),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => hadd r
      map_smul' := fun s a => by
        apply LinearMap.ext; intro b; apply TensorProduct.ext'; intro c d
        obtain ⟨A, B, hA, hB⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c d
        have hsm : ∀ r : ℤ, tensorProdTerm (𝕜 := 𝕜) n r (s • a) b c d =
            s • tensorProdTerm (𝕜 := 𝕜) n r a b c d := fun r => by
          simp only [tensorProdTerm, map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul',
            smul_add]
        change tensorProdPure (𝕜 := 𝕜) n (s • a) b c d =
          s • tensorProdPure (𝕜 := 𝕜) n a b c d
        rw [tensorProdPure_eq_sum_Icc n (s • a) b c d (A := A) (B := B)
            (fun r hr => by rw [hsm, hA r hr, smul_zero])
            (fun r hr => by rw [hsm, hB r hr, smul_zero]),
          tensorProdPure_eq_sum_Icc n a b c d hA hB, Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ => hsm r }

@[simp]
theorem tensorProd_tmul (n : ℤ) (a : V) (b : W) (c : V) (d : W) :
    tensorProd (𝕜 := 𝕜) n (a ⊗ₜ[𝕜] b) (c ⊗ₜ[𝕜] d) = tensorProdPure (𝕜 := 𝕜) n a b c d := rfl

/-- If `b` and `c` are even or odd, with the parities `|b|` and `|c|`, then the term with the index `r` in the product
`(a ⊗ b)₍ₙ₎(c ⊗ d)` is `(-1)^{|b||c|} a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d`. -/
theorem tensorProdTerm_homog (n r : ℤ) {pb pc : Parity} {a c : V} {b d : W}
    (hb : VertexSuperAlgebra.proj (𝕜 := 𝕜) pb b = b)
    (hc : VertexSuperAlgebra.proj (𝕜 := 𝕜) pc c = c) :
    tensorProdTerm (𝕜 := 𝕜) n r a b c d =
      Parity.koszulSign 𝕜 pb pc •
        ((VertexSuperAlgebra.prod (𝕜 := 𝕜) r a c) ⊗ₜ[𝕜]
          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - r) b d)) := by
  cases pb <;> cases pc
  · have hc' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.odd) (by decide) hc
    simp [tensorProdTerm, hc, hc']
  · have hb' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.odd) (by decide) hb
    have hc' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.even) (by decide) hc
    simp [tensorProdTerm, hb, hc, hb', hc']
  · have hc' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.odd) (by decide) hc
    simp [tensorProdTerm, hc, hc']
  · have hb' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.even) (by decide) hb
    have hc' := VertexSuperAlgebra.proj_eq_zero_of_homog (p := Parity.even) (by decide) hc
    simp [tensorProdTerm, hb, hc, hb', hc', TensorProduct.tmul_neg]

/-- The tensor product `V ⊗ W` of two vertex superalgebras over the same commutative `ℚ`-algebra `𝕜` is a vertex
superalgebra. The vacuum is `|0⟩ ⊗ |0⟩`, the translation operator is `T ⊗ 1 + 1 ⊗ T` (`tensorT`), the parity of
`a ⊗ b` is the sum of the parities of `a` and `b` (`tensorProj`), and the products are given by `tensorProd`. The
Borcherds identity follows from the locality of the fields (`VertexSuperAlgebra.ofLocality`). -/
@[instance_reducible]
def instVertexSuperAlgebraTensor : VertexSuperAlgebra 𝕜 (V ⊗[𝕜] W) :=
  VertexSuperAlgebra.ofLocality
    { proj := tensorProj
      proj_add := fun x => by
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [tensorProj_even_tmul, tensorProj_odd_tmul]
          have h1 : (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a) ⊗ₜ[𝕜]
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) +
            (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) ⊗ₜ[𝕜]
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) +
            ((VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a) ⊗ₜ[𝕜]
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) +
            (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) ⊗ₜ[𝕜]
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b)) =
            (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a +
              VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a) ⊗ₜ[𝕜]
            (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b +
              VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) := by
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
          rw [h1, VertexSuperAlgebra.proj_add, VertexSuperAlgebra.proj_add]
        | add x y hx hy =>
          rw [map_add, map_add]
          calc _ = (tensorProj Parity.even x + tensorProj Parity.odd x) +
                (tensorProj Parity.even y + tensorProj Parity.odd y) := by abel
            _ = x + y := by rw [hx, hy]
      proj_comp := fun p q x => by
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          cases p <;> cases q <;>
            simp [VertexSuperAlgebra.proj_ne Parity.even Parity.odd (by decide),
              VertexSuperAlgebra.proj_ne Parity.odd Parity.even (by decide)]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
          split_ifs <;> simp [map_add]
      vac := (VertexSuperAlgebra.vac (𝕜 := 𝕜)) ⊗ₜ[𝕜] (VertexSuperAlgebra.vac (𝕜 := 𝕜))
      proj_vac := by
        simp [VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac]
      T := tensorT
      proj_T := fun p x => by
        induction x using TensorProduct.inductionOn with
        | tmul a b =>
          cases p <;>
            simp [VertexSuperAlgebra.proj_T] <;> abel
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      T_vac := by simp [VertexSuperAlgebra.T_vac]
      prod := tensorProd
      proj_prod := fun n p q x y => by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
        | tmul a b =>
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
          | tmul c d =>
            have hhom : ∀ (pa pb pc pd : Parity),
                tensorProj (𝕜 := 𝕜) ((pa + pb) + (pc + pd))
                  (tensorProd n ((VertexSuperAlgebra.proj (𝕜 := 𝕜) pa a) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.proj (𝕜 := 𝕜) pb b))
                    ((VertexSuperAlgebra.proj (𝕜 := 𝕜) pc c) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.proj (𝕜 := 𝕜) pd d))) =
                tensorProd n ((VertexSuperAlgebra.proj (𝕜 := 𝕜) pa a) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.proj (𝕜 := 𝕜) pb b))
                  ((VertexSuperAlgebra.proj (𝕜 := 𝕜) pc c) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.proj (𝕜 := 𝕜) pd d)) := by
              intro pa pb pc pd
              rw [tensorProd_tmul]
              obtain ⟨A, B, hA, hB⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n
                (VertexSuperAlgebra.proj (𝕜 := 𝕜) pa a) (VertexSuperAlgebra.proj (𝕜 := 𝕜) pb b)
                (VertexSuperAlgebra.proj (𝕜 := 𝕜) pc c) (VertexSuperAlgebra.proj (𝕜 := 𝕜) pd d)
              rw [tensorProdPure_eq_sum_Icc _ _ _ _ _ hA hB, map_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [tensorProdTerm_homog n r (VertexSuperAlgebra.proj_self pb b)
                (VertexSuperAlgebra.proj_self pc c), map_smul]
              congr 1
              have hp : (pa + pb) + (pc + pd) = (pa + pc) + (pb + pd) := by
                cases pa <;> cases pb <;> cases pc <;> cases pd <;> rfl
              rw [hp]
              exact tensorProj_tmul_homog (VertexSuperAlgebra.proj_prod r pa pc a c)
                (VertexSuperAlgebra.proj_prod (n - 1 - r) pb pd b d)
            cases p <;> cases q <;>
              simp only [tensorProj_even_tmul, tensorProj_odd_tmul, map_add, LinearMap.add_apply]
            · rw [show Parity.even + Parity.even = (Parity.even + Parity.even) + (Parity.even + Parity.even) by rfl]
              have h1 := hhom Parity.even Parity.even Parity.even Parity.even
              have h2 := hhom Parity.even Parity.even Parity.odd Parity.odd
              have h3 := hhom Parity.odd Parity.odd Parity.even Parity.even
              have h4 := hhom Parity.odd Parity.odd Parity.odd Parity.odd
              simp only [Parity.even_add, Parity.odd_add_odd] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4]
            · have h1 := hhom Parity.even Parity.even Parity.even Parity.odd
              have h2 := hhom Parity.even Parity.even Parity.odd Parity.even
              have h3 := hhom Parity.odd Parity.odd Parity.even Parity.odd
              have h4 := hhom Parity.odd Parity.odd Parity.odd Parity.even
              simp only [Parity.even_add, Parity.add_even, Parity.odd_add_odd] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4]
            · have h1 := hhom Parity.even Parity.odd Parity.even Parity.even
              have h2 := hhom Parity.even Parity.odd Parity.odd Parity.odd
              have h3 := hhom Parity.odd Parity.even Parity.even Parity.even
              have h4 := hhom Parity.odd Parity.even Parity.odd Parity.odd
              simp only [Parity.even_add, Parity.add_even, Parity.odd_add_odd] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4]
            · have h1 := hhom Parity.even Parity.odd Parity.even Parity.odd
              have h2 := hhom Parity.even Parity.odd Parity.odd Parity.even
              have h3 := hhom Parity.odd Parity.even Parity.even Parity.odd
              have h4 := hhom Parity.odd Parity.even Parity.odd Parity.even
              simp only [Parity.even_add, Parity.add_even, Parity.odd_add_odd] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4]
      truncation := fun x y => by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ hx₁ hx₂ =>
          obtain ⟨N₁, h₁⟩ := hx₁; obtain ⟨N₂, h₂⟩ := hx₂
          exact ⟨max N₁ N₂, fun n hn => by
            rw [map_add, LinearMap.add_apply, h₁ n (by omega), h₂ n (by omega), add_zero]⟩
        | tmul a b =>
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ hy₁ hy₂ =>
            obtain ⟨N₁, h₁⟩ := hy₁; obtain ⟨N₂, h₂⟩ := hy₂
            exact ⟨max N₁ N₂, fun n hn => by
              rw [map_add, h₁ n (by omega), h₂ n (by omega), add_zero]⟩
          | tmul c d =>
            obtain ⟨N1e, h1e⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c)
            obtain ⟨N1o, h1o⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c)
            obtain ⟨N2e, h2e⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜)
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b) d
            obtain ⟨N2o, h2o⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜)
              (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b) d
            refine ⟨max N1e N1o + max N2e N2o + 1, fun n hn => ?_⟩
            rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc n a b c d
              (A := n - 1 - (max N2e N2o : ℤ)) (B := (max N1e N1o : ℤ) - 1)
              (fun r hr => tensorProdTerm_eq_zero_of_right n r a b c d (h2e _ (by omega)) (h2o _ (by omega)))
              (fun r hr => tensorProdTerm_eq_zero_of_left n r a b c d (h1e _ (by omega)) (h1o _ (by omega)))]
            rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      vac_neg_one := fun y => by
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [map_add, hy₁, hy₂]
        | tmul c d =>
          rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc (-1) _ _ c d (A := -1) (B := -1)
            (fun r hr => by
              have hne : (-1 : ℤ) - 1 - r ≠ -1 := by omega
              exact tensorProdTerm_eq_zero_of_right (-1) r _ _ c d
                (by rw [VertexSuperAlgebra.proj_vac]; exact VertexSuperAlgebra.vac_prod_ne _ d hne)
                (by rw [VertexSuperAlgebra.proj_odd_vac, map_zero, LinearMap.zero_apply]))
            (fun r hr => by
              have hne : r ≠ -1 := by omega
              exact tensorProdTerm_eq_zero_of_left (-1) r _ _ c d
                (VertexSuperAlgebra.vac_prod_ne r _ hne)
                (VertexSuperAlgebra.vac_prod_ne r _ hne))]
          simp only [Finset.Icc_self, Finset.sum_singleton, tensorProdTerm,
            show (-1 : ℤ) - 1 - -1 = -1 by omega, VertexSuperAlgebra.vac_neg_one,
            VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac, sub_zero,
            ← TensorProduct.add_tmul, VertexSuperAlgebra.proj_add]
      vac_prod_ne := fun n y hn => by
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => rw [map_add, hy₁, hy₂, add_zero]
        | tmul c d =>
          rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc n _ _ c d (A := -1) (B := -1)
            (fun r hr => tensorProdTerm_eq_zero_of_left n r _ _ c d
              (VertexSuperAlgebra.vac_prod_ne r _ (by omega))
              (VertexSuperAlgebra.vac_prod_ne r _ (by omega)))
            (fun r hr => tensorProdTerm_eq_zero_of_left n r _ _ c d
              (VertexSuperAlgebra.vac_prod_ne r _ (by omega))
              (VertexSuperAlgebra.vac_prod_ne r _ (by omega)))]
          simp only [Finset.Icc_self, Finset.sum_singleton, tensorProdTerm,
            VertexSuperAlgebra.proj_vac, VertexSuperAlgebra.proj_odd_vac, sub_zero,
            VertexSuperAlgebra.vac_prod_ne (n - 1 - -1) d (by omega), TensorProduct.tmul_zero,
            add_zero]
      prod_vac_neg_one := fun x => by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ hx₁ hx₂ => rw [map_add, LinearMap.add_apply, hx₁, hx₂]
        | tmul a b =>
          rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc (-1) a b _ _ (A := -1) (B := -1)
            (fun r hr => tensorProdTerm_eq_zero_of_right (-1) r a b _ _
              (VertexSuperAlgebra.prod_vac_nonneg _ _ (by omega))
              (VertexSuperAlgebra.prod_vac_nonneg _ _ (by omega)))
            (fun r hr => tensorProdTerm_eq_zero_of_left (-1) r a b _ _
              (by rw [VertexSuperAlgebra.proj_vac]; exact VertexSuperAlgebra.prod_vac_nonneg r a (by omega))
              (by rw [VertexSuperAlgebra.proj_odd_vac, map_zero]))]
          simp only [Finset.Icc_self, Finset.sum_singleton, tensorProdTerm,
            show (-1 : ℤ) - 1 - -1 = -1 by omega, VertexSuperAlgebra.proj_vac,
            VertexSuperAlgebra.proj_odd_vac, map_zero, TensorProduct.zero_tmul, add_zero,
            VertexSuperAlgebra.prod_vac_neg_one]
      prod_vac_nonneg := fun n x hn => by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ hx₁ hx₂ => rw [map_add, LinearMap.add_apply, hx₁, hx₂, add_zero]
        | tmul a b =>
          rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc n a b _ _ (A := 0) (B := -1)
            (fun r hr => tensorProdTerm_eq_zero_of_right n r a b _ _
              (VertexSuperAlgebra.prod_vac_nonneg _ _ (by omega))
              (VertexSuperAlgebra.prod_vac_nonneg _ _ (by omega)))
            (fun r hr => tensorProdTerm_eq_zero_of_left n r a b _ _
              (by rw [VertexSuperAlgebra.proj_vac]; exact VertexSuperAlgebra.prod_vac_nonneg r a (by omega))
              (by rw [VertexSuperAlgebra.proj_odd_vac, map_zero]))]
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      prod_T_left := fun n x y => by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, smul_add, hx₁, hx₂]
        | tmul a b =>
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ hy₁ hy₂ => simp only [map_add, smul_add, hy₁, hy₂]
          | tmul c d =>
            obtain ⟨A₁, B₁, hA₁, hB₁⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n
              (VertexSuperAlgebra.T (𝕜 := 𝕜) a) b c d
            obtain ⟨A₂, B₂, hA₂, hB₂⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n
              a (VertexSuperAlgebra.T (𝕜 := 𝕜) b) c d
            obtain ⟨A₃, B₃, hA₃, hB₃⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) (n - 1) a b c d
            let A := min (min A₁ A₂) A₃ - 1
            let B := max (max B₁ B₂) B₃ + 1
            rw [tensorT_tmul, map_add, LinearMap.add_apply, tensorProd_tmul, tensorProd_tmul,
              tensorProd_tmul,
              tensorProdPure_eq_sum_Icc n (VertexSuperAlgebra.T a) b c d (A := A + 1) (B := B + 1)
                (fun r hr => hA₁ r (by omega)) (fun r hr => hB₁ r (by omega)),
              tensorProdPure_eq_sum_Icc n a (VertexSuperAlgebra.T b) c d (A := A) (B := B)
                (fun r hr => hA₂ r (by omega)) (fun r hr => hB₂ r (by omega)),
              tensorProdPure_eq_sum_Icc (n - 1) a b c d (A := A) (B := B)
                (fun r hr => hA₃ r (by omega)) (fun r hr => hB₃ r (by omega)),
              Finset.smul_sum]
            -- In the first sum replace `r` by `r + 1`, and use `(Ta)₍ᵣ₊₁₎c = -(r+1) a₍ᵣ₎c`.
            have hshift :
                ∑ r ∈ Finset.Icc (A + 1) (B + 1),
                  tensorProdTerm (𝕜 := 𝕜) n r (VertexSuperAlgebra.T (𝕜 := 𝕜) a) b c d =
                ∑ r ∈ Finset.Icc A B,
                  (-(r + 1 : ℤ) : 𝕜) • tensorProdTerm (𝕜 := 𝕜) (n - 1) r a b c d := by
              refine Finset.sum_nbij' (fun r => r - 1) (fun r => r + 1)
                (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
                (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
                (fun r _ => by omega) (fun r _ => by omega) (fun r _ => ?_)
              simp only [tensorProdTerm, VertexSuperAlgebra.prod_T_left, TensorProduct.smul_tmul',
                smul_add]
              have h1 : r - 1 + 1 = r := by omega
              have h2 : n - 1 - r = n - 1 - 1 - (r - 1) := by omega
              rw [h1, h2]
            have hsecond :
                ∑ r ∈ Finset.Icc A B,
                  tensorProdTerm (𝕜 := 𝕜) n r a (VertexSuperAlgebra.T (𝕜 := 𝕜) b) c d =
                ∑ r ∈ Finset.Icc A B,
                  (-(n - 1 - r : ℤ) : 𝕜) • tensorProdTerm (𝕜 := 𝕜) (n - 1) r a b c d := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [tensorProdTerm, VertexSuperAlgebra.proj_T, ← map_sub,
                VertexSuperAlgebra.prod_T_left, TensorProduct.tmul_smul, smul_add]
              have h2 : n - 1 - r - 1 = n - 1 - 1 - r := by omega
              rw [h2]
            rw [hshift, hsecond, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← add_smul]
            congr 1; push_cast; ring
      T_prod := fun n x y => by
        induction x using TensorProduct.inductionOn with
        | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]; abel
        | tmul a b =>
          induction y using TensorProduct.inductionOn with
          | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]; abel
          | tmul c d =>
            obtain ⟨A₁, B₁, hA₁, hB₁⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n a b c d
            obtain ⟨A₂, B₂, hA₂, hB₂⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n
              (VertexSuperAlgebra.T (𝕜 := 𝕜) a) b c d
            obtain ⟨A₃, B₃, hA₃, hB₃⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n
              a (VertexSuperAlgebra.T (𝕜 := 𝕜) b) c d
            obtain ⟨A₄, B₄, hA₄, hB₄⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n
              a b (VertexSuperAlgebra.T (𝕜 := 𝕜) c) d
            obtain ⟨A₅, B₅, hA₅, hB₅⟩ := tensorProdPure_exists_bounds (𝕜 := 𝕜) n
              a b c (VertexSuperAlgebra.T (𝕜 := 𝕜) d)
            let A := min (min (min A₁ A₂) (min A₃ A₄)) A₅
            let B := max (max (max B₁ B₂) (max B₃ B₄)) B₅
            simp only [tensorT_tmul, map_add, LinearMap.add_apply, tensorProd_tmul]
            rw [tensorProdPure_eq_sum_Icc n a b c d (A := A) (B := B)
                (fun r hr => hA₁ r (by omega)) (fun r hr => hB₁ r (by omega)),
              tensorProdPure_eq_sum_Icc n (VertexSuperAlgebra.T (𝕜 := 𝕜) a) b c d (A := A) (B := B)
                (fun r hr => hA₂ r (by omega)) (fun r hr => hB₂ r (by omega)),
              tensorProdPure_eq_sum_Icc n a (VertexSuperAlgebra.T (𝕜 := 𝕜) b) c d (A := A) (B := B)
                (fun r hr => hA₃ r (by omega)) (fun r hr => hB₃ r (by omega)),
              tensorProdPure_eq_sum_Icc n a b (VertexSuperAlgebra.T (𝕜 := 𝕜) c) d (A := A) (B := B)
                (fun r hr => hA₄ r (by omega)) (fun r hr => hB₄ r (by omega)),
              tensorProdPure_eq_sum_Icc n a b c (VertexSuperAlgebra.T (𝕜 := 𝕜) d) (A := A) (B := B)
                (fun r hr => hA₅ r (by omega)) (fun r hr => hB₅ r (by omega)),
              map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [tensorProdTerm, map_add, tensorT_tmul, VertexSuperAlgebra.T_prod,
              VertexSuperAlgebra.proj_T, TensorProduct.add_tmul, TensorProduct.tmul_add]
            simp only [map_sub, LinearMap.sub_apply, TensorProduct.tmul_sub]
            abel
      locality := fun {p q x y} hx hy => by
        -- Every even or odd element of `V ⊗ W` is a finite sum of pure tensors `a ⊗ b` of the same parity, where `a`
        -- and `b` are even or odd.
        have hdecomp : ∀ (r : Parity) (z : V ⊗[𝕜] W), tensorProj (𝕜 := 𝕜) r z = z →
            ∃ (ι : Type) (_ : Fintype ι) (fV : ι → V) (fW : ι → W) (pV pW : ι → Parity),
              (∀ i, pV i + pW i = r) ∧
              (∀ i, VertexSuperAlgebra.proj (𝕜 := 𝕜) (pV i) (fV i) = fV i) ∧
              (∀ i, VertexSuperAlgebra.proj (𝕜 := 𝕜) (pW i) (fW i) = fW i) ∧
              z = ∑ i : ι, (fV i) ⊗ₜ[𝕜] (fW i) := by
          intro r z hz
          rw [← hz]
          clear hz
          induction z using TensorProduct.inductionOn with
          | tmul a b =>
            cases r with
            | even =>
              refine ⟨Fin 2, inferInstance,
                ![VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a,
                  VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a],
                ![VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b,
                  VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b],
                ![Parity.even, Parity.odd], ![Parity.even, Parity.odd],
                fun i => by fin_cases i <;> rfl,
                fun i => by fin_cases i <;> exact VertexSuperAlgebra.proj_self _ _,
                fun i => by fin_cases i <;> exact VertexSuperAlgebra.proj_self _ _,
                by simp [Fin.sum_univ_two]⟩
            | odd =>
              refine ⟨Fin 2, inferInstance,
                ![VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a,
                  VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd a],
                ![VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd b,
                  VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even b],
                ![Parity.even, Parity.odd], ![Parity.odd, Parity.even],
                fun i => by fin_cases i <;> rfl,
                fun i => by fin_cases i <;> exact VertexSuperAlgebra.proj_self _ _,
                fun i => by fin_cases i <;> exact VertexSuperAlgebra.proj_self _ _,
                by simp [Fin.sum_univ_two]⟩
          | add z₁ z₂ hz₁ hz₂ =>
            obtain ⟨ι₁, inst₁, fV₁, fW₁, pV₁, pW₁, hp₁, hV₁, hW₁, heq₁⟩ := hz₁
            obtain ⟨ι₂, inst₂, fV₂, fW₂, pV₂, pW₂, hp₂, hV₂, hW₂, heq₂⟩ := hz₂
            let _ := inst₁
            let _ := inst₂
            refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim fV₁ fV₂, Sum.elim fW₁ fW₂,
              Sum.elim pV₁ pV₂, Sum.elim pW₁ pW₂,
              fun i => by cases i with | inl i => exact hp₁ i | inr i => exact hp₂ i,
              fun i => by cases i with | inl i => exact hV₁ i | inr i => exact hV₂ i,
              fun i => by cases i with | inl i => exact hW₁ i | inr i => exact hW₂ i,
              by rw [map_add, heq₁, heq₂, Fintype.sum_sum_type]; rfl⟩
        -- Two pure tensors `a₁ ⊗ b₁` and `a₂ ⊗ b₂` are local if their factors are even or odd.
        have hpure : ∀ {pa₁ pb₁ pa₂ pb₂ : Parity} {a₁ a₂ : V} {b₁ b₂ : W},
            VertexSuperAlgebra.proj (𝕜 := 𝕜) pa₁ a₁ = a₁ →
            VertexSuperAlgebra.proj (𝕜 := 𝕜) pb₁ b₁ = b₁ →
            VertexSuperAlgebra.proj (𝕜 := 𝕜) pa₂ a₂ = a₂ →
            VertexSuperAlgebra.proj (𝕜 := 𝕜) pb₂ b₂ = b₂ →
            ∃ N : ℕ, ∀ (m n : ℤ) (z : V ⊗[𝕜] W),
              ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
                (tensorProd (m + N - j) (a₁ ⊗ₜ[𝕜] b₁) (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z) -
                  Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                    tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) (tensorProd (m + N - j) (a₁ ⊗ₜ[𝕜] b₁) z)) = 0 := by
          intro pa₁ pb₁ pa₂ pb₂ a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂
          obtain ⟨N₁, hlocV⟩ := VertexSuperAlgebra.locality (𝕜 := 𝕜) ha₁ ha₂
          obtain ⟨N₂, hlocW⟩ := VertexSuperAlgebra.locality (𝕜 := 𝕜) hb₁ hb₂
          refine ⟨N₁ + N₂, fun m n z => ?_⟩
          -- By linearity it is enough to consider `z = c ⊗ d`, where `c` and `d` are even or odd.
          suffices hcd : ∀ (pc pd : Parity) (c : V) (d : W),
              VertexSuperAlgebra.proj (𝕜 := 𝕜) pc c = c →
              VertexSuperAlgebra.proj (𝕜 := 𝕜) pd d = d →
              ∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                    (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) (c ⊗ₜ[𝕜] d)) -
                  Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                    tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                      (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) (c ⊗ₜ[𝕜] d))) = 0 by
            induction z using TensorProduct.inductionOn with
            | add z₁ z₂ hz₁ hz₂ =>
              simp only [map_add, smul_add]
              have hrearr : ∑ j ∈ Finset.range (N₁ + N₂ + 1),
                  ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    ((tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₁) +
                      tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₂)) -
                    (Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₁) +
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₂))) =
                (∑ j ∈ Finset.range (N₁ + N₂ + 1),
                  ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₁) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₁))) +
                (∑ j ∈ Finset.range (N₁ + N₂ + 1),
                  ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₂) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₂))) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by simp only [smul_sub, smul_add]; abel
              rw [hrearr, hz₁, hz₂, add_zero]
            | tmul c d =>
              have hsplit : c ⊗ₜ[𝕜] d =
                  (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c ⊗ₜ[𝕜]
                      VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even d +
                   VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even c ⊗ₜ[𝕜]
                      VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd d) +
                  (VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c ⊗ₜ[𝕜]
                      VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even d +
                   VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd c ⊗ₜ[𝕜]
                      VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.odd d) := by
                rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← TensorProduct.add_tmul,
                  VertexSuperAlgebra.proj_add, VertexSuperAlgebra.proj_add]
              have hadd_lem : ∀ z₁ z₂ : V ⊗[𝕜] W,
                  (∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₁) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₁))) = 0 →
                  (∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₂) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₂))) = 0 →
                  (∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) (z₁ + z₂)) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) (z₁ + z₂)))) = 0 := by
                intro z₁ z₂ h₁ h₂
                have hsp : ∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) (z₁ + z₂)) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) (z₁ + z₂))) =
                  (∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₁) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₁))) +
                  (∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) •
                    (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁)
                        (tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂) z₂) -
                      Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                        tensorProd (n + j) (a₂ ⊗ₜ[𝕜] b₂)
                          (tensorProd (m + (N₁ + N₂ : ℕ) - j) (a₁ ⊗ₜ[𝕜] b₁) z₂))) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => by
                    simp only [map_add, smul_add, smul_sub]; abel
                rw [hsp, h₁, h₂, add_zero]
              rw [hsplit]
              exact hadd_lem _ _
                (hadd_lem _ _ (hcd _ _ _ _ (VertexSuperAlgebra.proj_self _ _) (VertexSuperAlgebra.proj_self _ _))
                  (hcd _ _ _ _ (VertexSuperAlgebra.proj_self _ _) (VertexSuperAlgebra.proj_self _ _)))
                (hadd_lem _ _ (hcd _ _ _ _ (VertexSuperAlgebra.proj_self _ _) (VertexSuperAlgebra.proj_self _ _))
                  (hcd _ _ _ _ (VertexSuperAlgebra.proj_self _ _) (VertexSuperAlgebra.proj_self _ _)))
          -- Let `c` and `d` have the parities `pc` and `pd`. The numbers `Lo` and `Hi` below are chosen such that the
          -- terms of all sums over `u` and `r` are zero if one of these indices is not in `[Lo, Hi]`.
          intro pc pd c d hc hd
          obtain ⟨Na₂c, hNa₂c⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a₂ c
          obtain ⟨Na₁c, hNa₁c⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) a₁ c
          obtain ⟨Nb₂d, hNb₂d⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) b₂ d
          obtain ⟨Nb₁d, hNb₁d⟩ := VertexSuperAlgebra.truncation (𝕜 := 𝕜) b₁ d
          let LoR : ℤ := min (n - 1 - (Nb₂d : ℤ)) (m - 1 - (Nb₁d : ℤ)) - 2 * (N₁ + N₂ : ℤ) - 2
          let HiR : ℤ := max (Na₁c : ℤ) (Na₂c : ℤ) + 2 * (N₁ + N₂ : ℤ) + 2
          let Rset := Finset.Icc LoR HiR
          let Sset := Finset.Icc (min m n - 1 - HiR - 2 * (N₁ + N₂ : ℤ) - 2)
            (max m n + 2 * (N₁ + N₂ : ℤ) + 2 - 1 - LoR)
          have hbu : ∃ Bu : ℕ, ∀ r ∈ Rset,
              (∀ u : ℤ, (Bu : ℤ) ≤ u → VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c) = 0) ∧
              (∀ u : ℤ, (Bu : ℤ) ≤ u → VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₂
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₁ c) = 0) := by
            choose f₁ hf₁ using fun r : ℤ => VertexSuperAlgebra.truncation (𝕜 := 𝕜) a₁
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c)
            choose f₂ hf₂ using fun r : ℤ => VertexSuperAlgebra.truncation (𝕜 := 𝕜) a₂
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₁ c)
            refine ⟨max (Rset.sup f₁) (Rset.sup f₂), fun r hr =>
              ⟨fun u hu => hf₁ r u (by have := Finset.le_sup (f := f₁) hr; omega),
               fun u hu => hf₂ r u (by have := Finset.le_sup (f := f₂) hr; omega)⟩⟩
          have hbv : ∃ Bv : ℕ, ∀ s ∈ Sset,
              (∀ v : ℤ, (Bv : ℤ) ≤ v → VertexSuperAlgebra.prod (𝕜 := 𝕜) v b₁
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) s b₂ d) = 0) ∧
              (∀ v : ℤ, (Bv : ℤ) ≤ v → VertexSuperAlgebra.prod (𝕜 := 𝕜) v b₂
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) s b₁ d) = 0) := by
            choose g₁ hg₁ using fun s : ℤ => VertexSuperAlgebra.truncation (𝕜 := 𝕜) b₁
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) s b₂ d)
            choose g₂ hg₂ using fun s : ℤ => VertexSuperAlgebra.truncation (𝕜 := 𝕜) b₂
              (VertexSuperAlgebra.prod (𝕜 := 𝕜) s b₁ d)
            refine ⟨max (Sset.sup g₁) (Sset.sup g₂), fun s hs =>
              ⟨fun v hv => hg₁ s v (by have := Finset.le_sup (f := g₁) hs; omega),
               fun v hv => hg₂ s v (by have := Finset.le_sup (f := g₂) hs; omega)⟩⟩
          obtain ⟨Bu, hBu⟩ := hbu
          obtain ⟨Bv, hBv⟩ := hbv
          let Lo : ℤ := min (min LoR (m - 1 - (Bv : ℤ))) (n - 1 - (Bv : ℤ)) - 4 * (N₁ + N₂ : ℤ) - 4
          let Hi : ℤ := max HiR (Bu : ℤ) + 4 * (N₁ + N₂ : ℤ) + 4
          -- If `x` is even or odd and `x₍ₖ₎y = 0`, then `(proj p x)₍ₖ₎y = 0` for both parities `p`. The second
          -- statement is the same for the parts of `y`.
          have hproj_left_zero_W : ∀ {r' p' : Parity} {u' v' : W} {k' : ℤ},
              VertexSuperAlgebra.proj (𝕜 := 𝕜) r' u' = u' →
              VertexSuperAlgebra.prod (𝕜 := 𝕜) k' u' v' = 0 →
              VertexSuperAlgebra.prod (𝕜 := 𝕜) k' (VertexSuperAlgebra.proj (𝕜 := 𝕜) p' u') v' = 0 := by
            intro r' p' u' v' k' hu' h0
            by_cases h : p' = r'
            · subst h; rw [hu', h0]
            · rw [VertexSuperAlgebra.proj_eq_zero_of_homog h hu', map_zero, LinearMap.zero_apply]
          have hproj_right_zero_V : ∀ {r' p' : Parity} {u' v' : V} {k' : ℤ},
              VertexSuperAlgebra.proj (𝕜 := 𝕜) r' v' = v' →
              VertexSuperAlgebra.prod (𝕜 := 𝕜) k' u' v' = 0 →
              VertexSuperAlgebra.prod (𝕜 := 𝕜) k' u' (VertexSuperAlgebra.proj (𝕜 := 𝕜) p' v') = 0 := by
            intro r' p' u' v' k' hv' h0
            by_cases h : p' = r'
            · subst h; rw [hv', h0]
            · rw [VertexSuperAlgebra.proj_eq_zero_of_homog h hv', map_zero]
          -- The products of `a₁ ⊗ b₁`, with the index `M`, and `a₂ ⊗ b₂`, with the index `K`, applied to `c ⊗ d` in
          -- both orders, are sums over the square `[Lo, Hi] × [Lo, Hi]`.
          have hexpand_iter : ∀ (M K : ℤ)
              (hM : m ≤ M ∧ M ≤ m + (N₁ + N₂ : ℤ)) (hK : n ≤ K ∧ K ≤ n + (N₁ + N₂ : ℤ)),
              tensorProd M (a₁ ⊗ₜ[𝕜] b₁) (tensorProd K (a₂ ⊗ₜ[𝕜] b₂) (c ⊗ₜ[𝕜] d)) =
                (Parity.koszulSign 𝕜 pb₂ pc * Parity.koszulSign 𝕜 pb₁ (pa₂ + pc)) •
                  ∑ u ∈ Finset.Icc Lo Hi, ∑ r ∈ Finset.Icc Lo Hi,
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂ d)) := by
            intro M K hM hK
            rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc K a₂ b₂ c d (A := Lo) (B := Hi)
              (fun r hr => tensorProdTerm_eq_zero_of_right _ r a₂ b₂ c d
                (hproj_left_zero_W hb₂ (hNb₂d (K - 1 - r) (by omega)))
                (hproj_left_zero_W hb₂ (hNb₂d (K - 1 - r) (by omega))))
              (fun r hr => tensorProdTerm_eq_zero_of_left _ r a₂ b₂ c d
                (hproj_right_zero_V hc (hNa₂c r (by omega)))
                (hproj_right_zero_V hc (hNa₂c r (by omega))))]
            have hinner : ∀ r ∈ Finset.Icc Lo Hi,
                tensorProdTerm (𝕜 := 𝕜) K r a₂ b₂ c d =
                Parity.koszulSign 𝕜 pb₂ pc •
                  ((VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂ d)) :=
              fun r _ => tensorProdTerm_homog K r hb₂ hc
            rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, map_smul, map_sum, mul_smul]
            congr 1
            rw [Finset.sum_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hrR : r ∈ Rset
            · have ha₂c_hom : VertexSuperAlgebra.proj (𝕜 := 𝕜) (pa₂ + pc)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c) =
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c :=
                VertexSuperAlgebra.isHomog_prod r ha₂ hc
              have hsS : K - 1 - r ∈ Sset := by
                simp only [Rset, Sset, Finset.mem_Icc] at hrR ⊢; omega
              rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc M a₁ b₁ _ _ (A := Lo) (B := Hi)
                (fun u hu => tensorProdTerm_eq_zero_of_right _ u a₁ b₁ _ _
                  (hproj_left_zero_W hb₁ ((hBv _ hsS).1 (M - 1 - u) (by omega)))
                  (hproj_left_zero_W hb₁ ((hBv _ hsS).1 (M - 1 - u) (by omega))))
                (fun u hu => tensorProdTerm_eq_zero_of_left _ u a₁ b₁ _ _
                  (hproj_right_zero_V ha₂c_hom ((hBu r hrR).1 u (by omega)))
                  (hproj_right_zero_V ha₂c_hom ((hBu r hrR).1 u (by omega))))]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun u _ => tensorProdTerm_homog M u hb₁ ha₂c_hom
            · simp only [Rset, Finset.mem_Icc, not_and_or, not_le] at hrR
              rcases hrR with hrlo | hrhi
              · rw [hNb₂d (K - 1 - r) (by omega), TensorProduct.tmul_zero, map_zero]
                symm; rw [Finset.smul_sum]
                exact Finset.sum_eq_zero fun u _ => by rw [map_zero, TensorProduct.tmul_zero, smul_zero]
              · rw [hNa₂c r (by omega), TensorProduct.zero_tmul, map_zero]
                symm; rw [Finset.smul_sum]
                exact Finset.sum_eq_zero fun u _ => by rw [map_zero, TensorProduct.zero_tmul, smul_zero]
          have hexpand_iter2 : ∀ (M K : ℤ)
              (hM : m ≤ M ∧ M ≤ m + (N₁ + N₂ : ℤ)) (hK : n ≤ K ∧ K ≤ n + (N₁ + N₂ : ℤ)),
              tensorProd K (a₂ ⊗ₜ[𝕜] b₂) (tensorProd M (a₁ ⊗ₜ[𝕜] b₁) (c ⊗ₜ[𝕜] d)) =
                (Parity.koszulSign 𝕜 pb₁ pc * Parity.koszulSign 𝕜 pb₂ (pa₁ + pc)) •
                  ∑ u ∈ Finset.Icc Lo Hi, ∑ r ∈ Finset.Icc Lo Hi,
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁ d)) := by
            intro M K hM hK
            rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc M a₁ b₁ c d (A := Lo) (B := Hi)
              (fun u hu => tensorProdTerm_eq_zero_of_right _ u a₁ b₁ c d
                (hproj_left_zero_W hb₁ (hNb₁d (M - 1 - u) (by omega)))
                (hproj_left_zero_W hb₁ (hNb₁d (M - 1 - u) (by omega))))
              (fun u hu => tensorProdTerm_eq_zero_of_left _ u a₁ b₁ c d
                (hproj_right_zero_V hc (hNa₁c u (by omega)))
                (hproj_right_zero_V hc (hNa₁c u (by omega))))]
            have hinner : ∀ u ∈ Finset.Icc Lo Hi,
                tensorProdTerm (𝕜 := 𝕜) M u a₁ b₁ c d =
                Parity.koszulSign 𝕜 pb₁ pc •
                  ((VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ c) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁ d)) :=
              fun u _ => tensorProdTerm_homog M u hb₁ hc
            rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, map_smul, map_sum, mul_smul]
            congr 1
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases huR : u ∈ Rset
            · have ha₁c_hom : VertexSuperAlgebra.proj (𝕜 := 𝕜) (pa₁ + pc)
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ c) =
                  VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ c :=
                VertexSuperAlgebra.isHomog_prod u ha₁ hc
              have hsS : M - 1 - u ∈ Sset := by
                simp only [Rset, Sset, Finset.mem_Icc] at huR ⊢; omega
              rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc K a₂ b₂ _ _ (A := Lo) (B := Hi)
                (fun r hr => tensorProdTerm_eq_zero_of_right _ r a₂ b₂ _ _
                  (hproj_left_zero_W hb₂ ((hBv _ hsS).2 (K - 1 - r) (by omega)))
                  (hproj_left_zero_W hb₂ ((hBv _ hsS).2 (K - 1 - r) (by omega))))
                (fun r hr => tensorProdTerm_eq_zero_of_left _ r a₂ b₂ _ _
                  (hproj_right_zero_V ha₁c_hom ((hBu u huR).2 r (by omega)))
                  (hproj_right_zero_V ha₁c_hom ((hBu u huR).2 r (by omega))))]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ => tensorProdTerm_homog K r hb₂ ha₁c_hom
            · simp only [Rset, Finset.mem_Icc, not_and_or, not_le] at huR
              rcases huR with hulo | huhi
              · rw [hNb₁d (M - 1 - u) (by omega), TensorProduct.tmul_zero, map_zero]
                symm; rw [Finset.smul_sum]
                exact Finset.sum_eq_zero fun r _ => by rw [map_zero, TensorProduct.tmul_zero, smul_zero]
              · rw [hNa₁c u (by omega), TensorProduct.zero_tmul, map_zero]
                symm; rw [Finset.smul_sum]
                exact Finset.sum_eq_zero fun r _ => by rw [map_zero, TensorProduct.zero_tmul, smul_zero]
          -- The signs that belong to the two orders of the products are related as follows.
          have hsign_compat :
              Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) *
                (Parity.koszulSign 𝕜 pb₁ pc * Parity.koszulSign 𝕜 pb₂ (pa₁ + pc)) =
              (Parity.koszulSign 𝕜 pb₂ pc * Parity.koszulSign 𝕜 pb₁ (pa₂ + pc)) *
                (Parity.koszulSign 𝕜 pa₁ pa₂ * Parity.koszulSign 𝕜 pb₁ pb₂) := by
            cases pa₁ <;> cases pb₁ <;> cases pa₂ <;> cases pb₂ <;> cases pc <;>
              simp [Parity.koszulSign]
          -- The factor `(z-w)^(N₁+N₂)` is the product of `(z-w)^N₁` and `(z-w)^N₂`. For the coefficients this is the
          -- Chu–Vandermonde identity (`genChoose_add`).
          have hcv : ∀ G : ℕ → V ⊗[𝕜] W,
              ∑ j ∈ Finset.range (N₁ + N₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) • G j =
              ∑ j₁ ∈ Finset.range (N₁ + 1), ∑ j₂ ∈ Finset.range (N₂ + 1),
                (((-1 : 𝕜) ^ j₁ * (Nat.choose N₁ j₁ : 𝕜)) *
                  ((-1 : 𝕜) ^ j₂ * (Nat.choose N₂ j₂ : 𝕜))) • G (j₁ + j₂) := by
            intro G
            have hstep : ∀ j ∈ Finset.range (N₁ + N₂ + 1),
                ((-1 : 𝕜) ^ j * (Nat.choose (N₁ + N₂) j : 𝕜)) • G j =
                ∑ p ∈ Finset.antidiagonal j,
                  (((-1 : 𝕜) ^ p.1 * (Nat.choose N₁ p.1 : 𝕜)) *
                    ((-1 : 𝕜) ^ p.2 * (Nat.choose N₂ p.2 : 𝕜))) • G (p.1 + p.2) := by
              intro j _
              have hvand : (Nat.choose (N₁ + N₂) j : 𝕜) =
                  ∑ p ∈ Finset.antidiagonal j, (Nat.choose N₁ p.1 : 𝕜) * (Nat.choose N₂ p.2 : 𝕜) := by
                have hgc := genChoose_add (𝕜 := 𝕜) (N₁ : 𝕜) (N₂ : 𝕜) j
                rw [← Nat.cast_add, genChoose_natCast] at hgc
                rw [← hgc]
                refine Finset.sum_nbij' (fun k => (k, j - k)) (fun p => p.1)
                  (fun k hk => by simp only [Finset.mem_range, Finset.mem_antidiagonal] at hk ⊢; omega)
                  (fun p hp => by simp only [Finset.mem_range, Finset.mem_antidiagonal] at hp ⊢; omega)
                  (fun k _ => rfl)
                  (fun p hp => by simp only [Finset.mem_antidiagonal] at hp; exact Prod.ext rfl (by omega))
                  (fun k _ => by rw [genChoose_natCast, genChoose_natCast])
              rw [hvand, Finset.mul_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpj : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
              rw [hpj, ← hpj, pow_add]
              congr 1; ring
            rw [Finset.sum_congr rfl hstep]
            -- The sum over `j ≤ N₁ + N₂` and over the pairs `p` with `p.1 + p.2 = j` is the sum over `p.1 ≤ N₁` and
            -- `p.2 ≤ N₂`, because the binomial coefficients of all other terms are zero.
            have hbij :
                ∑ j ∈ Finset.range (N₁ + N₂ + 1), ∑ p ∈ Finset.antidiagonal j,
                  (((-1 : 𝕜) ^ p.1 * (Nat.choose N₁ p.1 : 𝕜)) *
                    ((-1 : 𝕜) ^ p.2 * (Nat.choose N₂ p.2 : 𝕜))) • G (p.1 + p.2) =
                ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
                  (((-1 : 𝕜) ^ p.1 * (Nat.choose N₁ p.1 : 𝕜)) *
                    ((-1 : 𝕜) ^ p.2 * (Nat.choose N₂ p.2 : 𝕜))) • G (p.1 + p.2) := by
              rw [Finset.sum_sigma']
              let T := ((Finset.range (N₁ + N₂ + 1)).sigma Finset.antidiagonal).filter
                (fun x => x.2.1 ≤ N₁ ∧ x.2.2 ≤ N₂)
              have hT : ∑ x ∈ (Finset.range (N₁ + N₂ + 1)).sigma Finset.antidiagonal,
                  (((-1 : 𝕜) ^ x.2.1 * (Nat.choose N₁ x.2.1 : 𝕜)) *
                    ((-1 : 𝕜) ^ x.2.2 * (Nat.choose N₂ x.2.2 : 𝕜))) • G (x.2.1 + x.2.2) =
                ∑ x ∈ T,
                  (((-1 : 𝕜) ^ x.2.1 * (Nat.choose N₁ x.2.1 : 𝕜)) *
                    ((-1 : 𝕜) ^ x.2.2 * (Nat.choose N₂ x.2.2 : 𝕜))) • G (x.2.1 + x.2.2) := by
                symm
                apply Finset.sum_subset (Finset.filter_subset _ _)
                intro x hx hxT
                simp only [Finset.mem_filter, not_and] at hxT
                by_cases h1 : x.2.1 ≤ N₁
                · have h2 : N₂ < x.2.2 := by have := hxT hx; omega
                  rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero, mul_zero, zero_smul]
                · rw [Nat.choose_eq_zero_of_lt (by omega : N₁ < x.2.1), Nat.cast_zero, mul_zero,
                    zero_mul, zero_smul]
              rw [hT]
              refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ ?_
              · intro x hx
                simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
                exact ⟨by omega, by omega⟩
              · intro p hp
                simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
                  Finset.mem_antidiagonal, Finset.mem_product] at hp ⊢
                exact ⟨⟨by omega, by simp⟩, by omega, by omega⟩
              · intro x hx
                simp only [T, Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal] at hx
                ext
                · exact hx.1.2
                · rfl
              · intro p _; rfl
              · intro x _; rfl
            rw [hbij, Finset.sum_product]
          -- After `hcv`, write every term with `hexpand_iter` and `hexpand_iter2`, and substitute `u = U + N₁ - j₁` and
          -- `r = R + j₁`. If `Aᵢ` and `Bᵢ` are the modes of `aᵢ` and `bᵢ`, then the commutator on `V ⊗ W` is
          -- `[A₁, A₂] ⊗ B₁B₂ + A₂A₁ ⊗ [B₁, B₂]`, up to signs.
          rw [hcv]
          have hterm_j : ∀ j₁ ∈ Finset.range (N₁ + 1), ∀ j₂ ∈ Finset.range (N₂ + 1),
              tensorProd (m + (N₁ + N₂ : ℕ) - (j₁ + j₂ : ℕ)) (a₁ ⊗ₜ[𝕜] b₁)
                  (tensorProd (n + (j₁ + j₂ : ℕ)) (a₂ ⊗ₜ[𝕜] b₂) (c ⊗ₜ[𝕜] d)) -
                Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                  tensorProd (n + (j₁ + j₂ : ℕ)) (a₂ ⊗ₜ[𝕜] b₂)
                    (tensorProd (m + (N₁ + N₂ : ℕ) - (j₁ + j₂ : ℕ)) (a₁ ⊗ₜ[𝕜] b₁) (c ⊗ₜ[𝕜] d)) =
              (Parity.koszulSign 𝕜 pb₂ pc * Parity.koszulSign 𝕜 pb₁ (pa₂ + pc)) •
                ∑ U ∈ Finset.Icc (Lo - (N₁ : ℤ)) (Hi + (N₁ : ℤ)),
                  ∑ R ∈ Finset.Icc (Lo - (N₁ : ℤ)) (Hi + (N₁ : ℤ)),
                    ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂ c) -
                      Parity.koszulSign 𝕜 pa₁ pa₂ •
                        VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂ d)) +
                    Parity.koszulSign 𝕜 pa₁ pa₂ •
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂ d) -
                      Parity.koszulSign 𝕜 pb₁ pb₂ •
                        VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁ d))) := by
            intro j₁ hj₁ j₂ hj₂
            have h1 : j₁ ≤ N₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
            have h2 : j₂ ≤ N₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
            rw [hexpand_iter _ _ (by omega) (by omega), hexpand_iter2 _ _ (by omega) (by omega),
              smul_smul, hsign_compat,
              mul_smul (Parity.koszulSign 𝕜 pb₂ pc * Parity.koszulSign 𝕜 pb₁ (pa₂ + pc)),
              ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
            congr 1
            -- The terms with `u` or `r` outside of `[Lo, Hi]` are zero, so the intervals of the sums can be enlarged.
            let M := m + (N₁ + N₂ : ℕ) - (j₁ + j₂ : ℕ)
            let K := n + (j₁ + j₂ : ℕ)
            have hpad : ∀ (u r : ℤ), (u ∉ Finset.Icc Lo Hi ∨ r ∉ Finset.Icc Lo Hi) →
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c)) ⊗ₜ[𝕜]
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂ d)) -
                (Parity.koszulSign 𝕜 pa₁ pa₂ * Parity.koszulSign 𝕜 pb₁ pb₂) •
                  ((VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ c)) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁ d))) = 0 := by
              intro u r hor
              have hterm1 : (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c)) ⊗ₜ[𝕜]
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂ d)) = 0 := by
                by_cases hrR : r ∈ Rset
                · have hsS : K - 1 - r ∈ Sset := by simp only [Rset, Sset, Finset.mem_Icc] at hrR ⊢; omega
                  rcases hor with hu | hr
                  · simp only [Finset.mem_Icc, not_and_or, not_le] at hu
                    rcases hu with hulo | huhi
                    · rw [(hBv _ hsS).1 (M - 1 - u) (by omega), TensorProduct.tmul_zero]
                    · rw [(hBu r hrR).1 u (by omega), TensorProduct.zero_tmul]
                  · simp only [Rset, Finset.mem_Icc] at hrR hr; omega
                · simp only [Rset, Finset.mem_Icc, not_and_or, not_le] at hrR
                  rcases hrR with hrlo | hrhi
                  · rw [hNb₂d (K - 1 - r) (by omega), map_zero, TensorProduct.tmul_zero]
                  · rw [hNa₂c r (by omega), map_zero, TensorProduct.zero_tmul]
              have hterm2 : (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ c)) ⊗ₜ[𝕜]
                  (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁ d)) = 0 := by
                by_cases huR : u ∈ Rset
                · have hsS : M - 1 - u ∈ Sset := by simp only [Rset, Sset, Finset.mem_Icc] at huR ⊢; omega
                  rcases hor with hu | hr
                  · simp only [Rset, Finset.mem_Icc] at huR hu; omega
                  · simp only [Finset.mem_Icc, not_and_or, not_le] at hr
                    rcases hr with hrlo | hrhi
                    · rw [(hBv _ hsS).2 (K - 1 - r) (by omega), TensorProduct.tmul_zero]
                    · rw [(hBu u huR).2 r (by omega), TensorProduct.zero_tmul]
                · simp only [Rset, Finset.mem_Icc, not_and_or, not_le] at huR
                  rcases huR with hulo | huhi
                  · rw [hNb₁d (M - 1 - u) (by omega), map_zero, TensorProduct.tmul_zero]
                  · rw [hNa₁c u (by omega), map_zero, TensorProduct.zero_tmul]
              rw [hterm1, hterm2, smul_zero, sub_self]
            -- Extend the sum over `[Lo, Hi] × [Lo, Hi]` to the larger rectangle `Iu × Ir`, and substitute
            -- `u = U + N₁ - j₁` and `r = R + j₁`.
            have h1sub :
                ∑ u ∈ Finset.Icc Lo Hi,
                  (∑ r ∈ Finset.Icc Lo Hi,
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂ d)) -
                  (Parity.koszulSign 𝕜 pa₁ pa₂ * Parity.koszulSign 𝕜 pb₁ pb₂) •
                    ∑ r ∈ Finset.Icc Lo Hi,
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) r a₂ (VertexSuperAlgebra.prod (𝕜 := 𝕜) u a₁ c)) ⊗ₜ[𝕜]
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - r) b₂
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - u) b₁ d))) =
                ∑ p ∈ Finset.Icc Lo Hi ×ˢ Finset.Icc Lo Hi,
                  ((VertexSuperAlgebra.prod (𝕜 := 𝕜) p.1 a₁ (VertexSuperAlgebra.prod (𝕜 := 𝕜) p.2 a₂ c)) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - p.1) b₁
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - p.2) b₂ d)) -
                  (Parity.koszulSign 𝕜 pa₁ pa₂ * Parity.koszulSign 𝕜 pb₁ pb₂) •
                    ((VertexSuperAlgebra.prod (𝕜 := 𝕜) p.2 a₂ (VertexSuperAlgebra.prod (𝕜 := 𝕜) p.1 a₁ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - p.2) b₂
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - p.1) b₁ d)))) := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            rw [h1sub]
            let Iu := Finset.Icc (Lo - (j₁ : ℤ)) (Hi + 2 * (N₁ : ℤ) - (j₁ : ℤ))
            let Ir := Finset.Icc (Lo - (N₁ : ℤ) + (j₁ : ℤ)) (Hi + (N₁ : ℤ) + (j₁ : ℤ))
            have hpad_prod :
                ∑ p ∈ Finset.Icc Lo Hi ×ˢ Finset.Icc Lo Hi,
                  ((VertexSuperAlgebra.prod (𝕜 := 𝕜) p.1 a₁ (VertexSuperAlgebra.prod (𝕜 := 𝕜) p.2 a₂ c)) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - p.1) b₁
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - p.2) b₂ d)) -
                  (Parity.koszulSign 𝕜 pa₁ pa₂ * Parity.koszulSign 𝕜 pb₁ pb₂) •
                    ((VertexSuperAlgebra.prod (𝕜 := 𝕜) p.2 a₂ (VertexSuperAlgebra.prod (𝕜 := 𝕜) p.1 a₁ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - p.2) b₂
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - p.1) b₁ d)))) =
                ∑ p ∈ Iu ×ˢ Ir,
                  ((VertexSuperAlgebra.prod (𝕜 := 𝕜) p.1 a₁ (VertexSuperAlgebra.prod (𝕜 := 𝕜) p.2 a₂ c)) ⊗ₜ[𝕜]
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - p.1) b₁
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - p.2) b₂ d)) -
                  (Parity.koszulSign 𝕜 pa₁ pa₂ * Parity.koszulSign 𝕜 pb₁ pb₂) •
                    ((VertexSuperAlgebra.prod (𝕜 := 𝕜) p.2 a₂ (VertexSuperAlgebra.prod (𝕜 := 𝕜) p.1 a₁ c)) ⊗ₜ[𝕜]
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (K - 1 - p.2) b₂
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (M - 1 - p.1) b₁ d)))) := by
              apply Finset.sum_subset (Finset.product_subset_product
                (Finset.Icc_subset_Icc (by omega) (by omega))
                (Finset.Icc_subset_Icc (by omega) (by omega)))
              intro p _ hp
              simp only [Finset.mem_product, not_and_or] at hp
              exact hpad p.1 p.2 hp
            rw [hpad_prod, ← Finset.sum_product']
            refine Finset.sum_nbij' (fun p => (p.1 - (N₁ : ℤ) + (j₁ : ℤ), p.2 - (j₁ : ℤ)))
              (fun q => (q.1 + (N₁ : ℤ) - (j₁ : ℤ), q.2 + (j₁ : ℤ)))
              (fun p hp => by simp only [Iu, Ir, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega)
              (fun q hq => by simp only [Iu, Ir, Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega)
              (fun p _ => by ext <;> dsimp <;> omega)
              (fun q _ => by ext <;> dsimp <;> omega) (fun p _ => ?_)
            have hu_eq : p.1 - (N₁ : ℤ) + (j₁ : ℤ) + (N₁ : ℤ) - (j₁ : ℤ) = p.1 := by omega
            have hr_eq : p.2 - (j₁ : ℤ) + (j₁ : ℤ) = p.2 := by omega
            have hM_eq : M - 1 - p.1 = m - 1 - (p.1 - (N₁ : ℤ) + (j₁ : ℤ)) + (N₂ : ℤ) - (j₂ : ℤ) := by
              dsimp only [M]; omega
            have hK_eq : K - 1 - p.2 = n - 1 - (p.2 - (j₁ : ℤ)) + (j₂ : ℤ) := by
              dsimp only [K]; omega
            rw [hu_eq, hr_eq, hM_eq, hK_eq]
            simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul',
              TensorProduct.tmul_smul, smul_sub, smul_smul]
            abel
          -- Exchange the sums over `j₁` and `j₂` with the sums over `U` and `R`. In every term one factor is then zero,
          -- by the locality in `V` (`hlocV`) or in `W` (`hlocW`).
          have hstep_all :
              ∑ j₁ ∈ Finset.range (N₁ + 1), ∑ j₂ ∈ Finset.range (N₂ + 1),
                (((-1 : 𝕜) ^ j₁ * (Nat.choose N₁ j₁ : 𝕜)) *
                  ((-1 : 𝕜) ^ j₂ * (Nat.choose N₂ j₂ : 𝕜))) •
                (tensorProd (m + (N₁ + N₂ : ℕ) - (j₁ + j₂ : ℕ)) (a₁ ⊗ₜ[𝕜] b₁)
                    (tensorProd (n + (j₁ + j₂ : ℕ)) (a₂ ⊗ₜ[𝕜] b₂) (c ⊗ₜ[𝕜] d)) -
                  Parity.koszulSign 𝕜 (pa₁ + pb₁) (pa₂ + pb₂) •
                    tensorProd (n + (j₁ + j₂ : ℕ)) (a₂ ⊗ₜ[𝕜] b₂)
                      (tensorProd (m + (N₁ + N₂ : ℕ) - (j₁ + j₂ : ℕ)) (a₁ ⊗ₜ[𝕜] b₁) (c ⊗ₜ[𝕜] d))) =
              (Parity.koszulSign 𝕜 pb₂ pc * Parity.koszulSign 𝕜 pb₁ (pa₂ + pc)) •
                ∑ U ∈ Finset.Icc (Lo - (N₁ : ℤ)) (Hi + (N₁ : ℤ)),
                  ∑ R ∈ Finset.Icc (Lo - (N₁ : ℤ)) (Hi + (N₁ : ℤ)),
                    ((∑ j₁ ∈ Finset.range (N₁ + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose N₁ j₁ : 𝕜)) •
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁
                            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂ c) -
                          Parity.koszulSign 𝕜 pa₁ pa₂ •
                            VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂
                              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁ c))) ⊗ₜ[𝕜]
                      (∑ j₂ ∈ Finset.range (N₂ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₂ j₂ : 𝕜)) •
                        VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂ d)) +
                    Parity.koszulSign 𝕜 pa₁ pa₂ •
                      (∑ j₁ ∈ Finset.range (N₁ + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose N₁ j₁ : 𝕜)) •
                        VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁ c)) ⊗ₜ[𝕜]
                      (∑ j₂ ∈ Finset.range (N₂ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₂ j₂ : 𝕜)) •
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁
                            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂ d) -
                          Parity.koszulSign 𝕜 pb₁ pb₂ •
                            VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂
                              (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁ d)))) := by
            trans (Parity.koszulSign 𝕜 pb₂ pc * Parity.koszulSign 𝕜 pb₁ (pa₂ + pc)) •
              ∑ j₁ ∈ Finset.range (N₁ + 1), ∑ j₂ ∈ Finset.range (N₂ + 1),
                ∑ U ∈ Finset.Icc (Lo - (N₁ : ℤ)) (Hi + (N₁ : ℤ)),
                  ∑ R ∈ Finset.Icc (Lo - (N₁ : ℤ)) (Hi + (N₁ : ℤ)),
                    ((((-1 : 𝕜) ^ j₁ * (Nat.choose N₁ j₁ : 𝕜)) *
                      ((-1 : 𝕜) ^ j₂ * (Nat.choose N₂ j₂ : 𝕜))) •
                      ((VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂ c) -
                        Parity.koszulSign 𝕜 pa₁ pa₂ •
                          VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂
                            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁ c)) ⊗ₜ[𝕜]
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂ d)) +
                      Parity.koszulSign 𝕜 pa₁ pa₂ •
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁ c)) ⊗ₜ[𝕜]
                        (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁
                          (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂ d) -
                        Parity.koszulSign 𝕜 pb₁ pb₂ •
                          VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂
                            (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁ d))))
            · rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
              rw [hterm_j j₁ hj₁ j₂ hj₂, smul_comm, Finset.smul_sum]
              congr 1
              refine Finset.sum_congr rfl fun U _ => by rw [Finset.smul_sum]
            · congr 1
              -- Exchange the sums over `j₁` and `j₂` with the sums over `U` and `R`.
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext j₂
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext j₁
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun R _ => ?_
              rw [Finset.sum_comm]
              simp only [smul_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
                TensorProduct.tmul_sum, Finset.smul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
                simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
                congr 1; ring
              · refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
                simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
                congr 1; ring
          rw [hstep_all]
          suffices hzero : ∀ U R : ℤ,
              (∑ j₁ ∈ Finset.range (N₁ + 1), ((-1 : 𝕜) ^ j₁ * (Nat.choose N₁ j₁ : 𝕜)) •
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂ c) -
                  Parity.koszulSign 𝕜 pa₁ pa₂ •
                    VertexSuperAlgebra.prod (𝕜 := 𝕜) (R + j₁) a₂
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (U + N₁ - j₁) a₁ c))) = 0 ∧
              (∑ j₂ ∈ Finset.range (N₂ + 1), ((-1 : 𝕜) ^ j₂ * (Nat.choose N₂ j₂ : 𝕜)) •
                (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁
                    (VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂ d) -
                  Parity.koszulSign 𝕜 pb₁ pb₂ •
                    VertexSuperAlgebra.prod (𝕜 := 𝕜) (n - 1 - R + j₂) b₂
                      (VertexSuperAlgebra.prod (𝕜 := 𝕜) (m - 1 - U + N₂ - j₂) b₁ d))) = 0 by
            rw [Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun R _ => by
              rw [(hzero U R).1, (hzero U R).2, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
                smul_zero, add_zero], smul_zero]
          intro U R
          exact ⟨hlocV U R c, hlocW (m - 1 - U) (n - 1 - R) d⟩
        -- For a family `F` of vectors with two integer indices, the condition of locality of order `M₁` implies the
        -- condition of every order `M₂ ≥ M₁`.
        have hloc_mono : ∀ {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (F : ℤ → ℤ → V ⊗[𝕜] W),
            (∀ m n : ℤ, ∑ j ∈ Finset.range (M₁ + 1), ((-1 : 𝕜) ^ j * (Nat.choose M₁ j : 𝕜)) •
              F (m + M₁ - j) (n + j) = 0) →
            (∀ m n : ℤ, ∑ j ∈ Finset.range (M₂ + 1), ((-1 : 𝕜) ^ j * (Nat.choose M₂ j : 𝕜)) •
              F (m + M₂ - j) (n + j) = 0) := by
          intro M₁ M₂ hM F hF
          induction M₂, hM using Nat.le_induction with
          | base => exact hF
          | succ M _ ih =>
            intro m n
            have h1 := ih (m + 1) n
            have h2 := ih m (n + 1)
            have hdiff : (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
                F (m + 1 + M - j) (n + j)) -
              (∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
                F (m + M - j) (n + 1 + j)) = 0 := by rw [h1, h2, sub_self]
            rw [← hdiff]
            have hL :
                ∑ j ∈ Finset.range (M + 2), ((-1 : 𝕜) ^ j * (Nat.choose (M + 1) j : 𝕜)) •
                  F (m + (M + 1 : ℕ) - j) (n + j) =
                F (m + (M + 1 : ℕ)) n +
                  ∑ j ∈ Finset.range (M + 1),
                    ((-1 : 𝕜) ^ (j + 1) * ((Nat.choose M j : 𝕜) + (Nat.choose M (j + 1) : 𝕜))) •
                      F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
              rw [Finset.sum_range_succ', add_comm]
              simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
                Nat.cast_zero, sub_zero, add_zero]
              congr 1
              refine Finset.sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ', Nat.cast_add]
            have hR1 :
                ∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
                  F (m + 1 + M - j) (n + j) =
                F (m + (M + 1 : ℕ)) n +
                  ∑ j ∈ Finset.range (M + 1),
                    ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M (j + 1) : 𝕜)) •
                      F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
              rw [Finset.sum_range_succ', add_comm]
              have htop : ((-1 : 𝕜) ^ (M + 1) * (Nat.choose M (M + 1) : 𝕜)) •
                  F (m + (M + 1 : ℕ) - (M + 1 : ℕ)) (n + (M + 1 : ℕ)) = 0 := by
                rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M), Nat.cast_zero, mul_zero, zero_smul]
              rw [Finset.sum_range_succ, htop, add_zero]
              simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
                Nat.cast_zero, sub_zero, add_zero]
              congr 1
              · congr 1; omega
              · refine Finset.sum_congr rfl fun j _ => by congr 2; omega
            have hR2 :
                -(∑ j ∈ Finset.range (M + 1), ((-1 : 𝕜) ^ j * (Nat.choose M j : 𝕜)) •
                  F (m + M - j) (n + 1 + j)) =
                ∑ j ∈ Finset.range (M + 1),
                  ((-1 : 𝕜) ^ (j + 1) * (Nat.choose M j : 𝕜)) •
                    F (m + (M + 1 : ℕ) - (j + 1 : ℕ)) (n + (j + 1 : ℕ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← neg_smul, pow_succ]
              congr 1
              · ring
              · congr 1 <;> omega
            rw [hL, sub_eq_add_neg, hR1, hR2, add_assoc, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by rw [← add_smul]; congr 1; ring
        -- Write `x` and `y` as sums of pure tensors. They are local of order `N`, where `N` is the maximum of the
        -- orders `Npair` for the pairs of pure tensors.
        obtain ⟨ι₁, inst₁, fV₁, fW₁, pV₁, pW₁, hp₁, hV₁, hW₁, hx_eq⟩ := hdecomp p x hx
        obtain ⟨ι₂, inst₂, fV₂, fW₂, pV₂, pW₂, hp₂, hV₂, hW₂, hy_eq⟩ := hdecomp q y hy
        let _ := inst₁
        let _ := inst₂
        choose Npair hNpair using fun (ij : ι₁ × ι₂) =>
          hpure (hV₁ ij.1) (hW₁ ij.1) (hV₂ ij.2) (hW₂ ij.2)
        let N : ℕ := (Finset.univ : Finset (ι₁ × ι₂)).sup Npair
        refine ⟨N, fun m n z => ?_⟩
        rw [hx_eq, hy_eq]
        have hlin :
            ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
              (tensorProd (m + N - j) (∑ i : ι₁, fV₁ i ⊗ₜ[𝕜] fW₁ i)
                  (tensorProd (n + j) (∑ k : ι₂, fV₂ k ⊗ₜ[𝕜] fW₂ k) z) -
                Parity.koszulSign 𝕜 p q •
                  tensorProd (n + j) (∑ k : ι₂, fV₂ k ⊗ₜ[𝕜] fW₂ k)
                    (tensorProd (m + N - j) (∑ i : ι₁, fV₁ i ⊗ₜ[𝕜] fW₁ i) z)) =
            ∑ ij : ι₁ × ι₂,
              ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
                (tensorProd (m + N - j) (fV₁ ij.1 ⊗ₜ[𝕜] fW₁ ij.1)
                    (tensorProd (n + j) (fV₂ ij.2 ⊗ₜ[𝕜] fW₂ ij.2) z) -
                  Parity.koszulSign 𝕜 (pV₁ ij.1 + pW₁ ij.1) (pV₂ ij.2 + pW₂ ij.2) •
                    tensorProd (n + j) (fV₂ ij.2 ⊗ₜ[𝕜] fW₂ ij.2)
                      (tensorProd (m + N - j) (fV₁ ij.1 ⊗ₜ[𝕜] fW₁ ij.1) z)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
          have h1 : tensorProd (m + N - j) (∑ i : ι₁, fV₁ i ⊗ₜ[𝕜] fW₁ i)
              (tensorProd (n + j) (∑ k : ι₂, fV₂ k ⊗ₜ[𝕜] fW₂ k) z) =
              ∑ i : ι₁, ∑ k : ι₂,
                tensorProd (m + N - j) (fV₁ i ⊗ₜ[𝕜] fW₁ i)
                  (tensorProd (n + j) (fV₂ k ⊗ₜ[𝕜] fW₂ k) z) := by
            simp only [map_sum, LinearMap.sum_apply]
            rw [Finset.sum_comm]
          have h2 : Parity.koszulSign 𝕜 p q •
              tensorProd (n + j) (∑ k : ι₂, fV₂ k ⊗ₜ[𝕜] fW₂ k)
                (tensorProd (m + N - j) (∑ i : ι₁, fV₁ i ⊗ₜ[𝕜] fW₁ i) z) =
              ∑ i : ι₁, ∑ k : ι₂,
                Parity.koszulSign 𝕜 p q •
                  tensorProd (n + j) (fV₂ k ⊗ₜ[𝕜] fW₂ k)
                    (tensorProd (m + N - j) (fV₁ i ⊗ₜ[𝕜] fW₁ i) z) := by
            simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
          rw [h1, h2, ← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hp₁ i, hp₂ k]
        rw [hlin]
        refine Finset.sum_eq_zero fun ij _ => ?_
        have hle : Npair ij ≤ N := Finset.le_sup (Finset.mem_univ ij)
        exact hloc_mono hle
          (fun u v => tensorProd u (fV₁ ij.1 ⊗ₜ[𝕜] fW₁ ij.1)
              (tensorProd v (fV₂ ij.2 ⊗ₜ[𝕜] fW₂ ij.2) z) -
            Parity.koszulSign 𝕜 (pV₁ ij.1 + pW₁ ij.1) (pV₂ ij.2 + pW₂ ij.2) •
              tensorProd v (fV₂ ij.2 ⊗ₜ[𝕜] fW₂ ij.2)
                (tensorProd u (fV₁ ij.1 ⊗ₜ[𝕜] fW₁ ij.1) z))
          (fun u v => hNpair ij u v z) m n }

attribute [instance] instVertexSuperAlgebraTensor

end TensorProductVA

end VertexAlgebraTools
