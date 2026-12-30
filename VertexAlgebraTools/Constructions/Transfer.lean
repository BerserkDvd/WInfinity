module

public import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.Module

/-!
# Transfer of vertex algebra structures

The first three constructions make a module into a vertex algebra. They are definitions and not instances.

* `VertexAlgebraTools.VertexAlgebra.ofInjective`: let bilinear products on `U` become the products of a vertex algebra
  `V` under an injective semilinear map `U → V` whose range contains the vacuum. Then `U` is a vertex algebra. Examples
  are subalgebras and forms over a smaller ring of parameters, for example over `ℚ[t]` in an algebra over `ℚ(t)`. (Forms
  over `ℤ` are not included, because all base rings contain `ℚ`.)
* `VertexAlgebraTools.VertexAlgebra.restrictScalars`: a vertex algebra over `S` is a vertex algebra over `R`, if `S` is
  an `R`-algebra.
* `VertexAlgebraTools.VertexAlgebra.ofSpanning`: let bilinear products on `V` extend the products of a vertex algebra
  `U` along a semilinear map `U → V` whose range spans `V`. Then `V` is a vertex algebra. Examples are the base change
  and quotients. A linear map from `V` to a vertex algebra is a homomorphism if its composition with `U → V` is one
  (`isVertexHom_of_spanning`).
* `VertexAlgEquiv R V W`: the isomorphisms of vertex algebras, with the inverse (`symm`) and the composition (`trans`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-- The parity projections of a purely even space. -/
def evenProj (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] : Parity → V →ₗ[R] V
  | Parity.even => LinearMap.id
  | Parity.odd => 0

@[simp] theorem evenProj_even {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (a : V) :
    evenProj R V Parity.even a = a := rfl

@[simp] theorem evenProj_odd {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (a : V) :
    evenProj R V Parity.odd a = 0 := rfl

section Injective

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {U V : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V] [VertexAlgebra S V]

/-- A vertex algebra structure on `U`, pulled back along an injective semilinear map. -/
@[instance_reducible]
def VertexAlgebra.ofInjective (φ : U →ₛₗ[σ] V) (hφ : Function.Injective φ) (Ω : U) (P : ℤ → U →ₗ[R] U →ₗ[R] U)
    (hΩ : φ Ω = vac (𝕜 := S))
    (hP : ∀ (n : ℤ) (a b : U), φ (P n a b) = prod (𝕜 := S) n (φ a) (φ b)) :
    VertexAlgebra R U where
  proj := evenProj R U
  proj_add a := by simp
  proj_comp p q a := by cases p <;> cases q <;> simp
  vac := Ω
  proj_vac := rfl
  T := (P (-2)).flip Ω
  proj_T p a := by cases p <;> simp
  T_vac := hφ (by rw [LinearMap.flip_apply, hP, hΩ, prod_neg_two_vac, T_vac, map_zero])
  prod := P
  proj_prod n p q a b := by cases p <;> cases q <;> simp
  truncation a b := by
    obtain ⟨N, hN⟩ := truncation (𝕜 := S) (φ a) (φ b)
    exact ⟨N, fun n hn => hφ (by rw [hP, hN n hn, map_zero])⟩
  vac_neg_one b := hφ (by rw [hP, hΩ, vac_neg_one])
  vac_prod_ne n b hn := hφ (by rw [hP, hΩ, vac_prod_ne n _ hn, map_zero])
  prod_vac_neg_one a := hφ (by rw [hP, hΩ, prod_vac_neg_one])
  prod_vac_nonneg n a hn := hφ (by rw [hP, hΩ, prod_vac_nonneg n _ hn, map_zero])
  prod_T_left n a b := hφ (by
    rw [LinearMap.flip_apply, hP, hP, hΩ, prod_neg_two_vac, prod_T_left, map_smulₛₗ, hP, map_neg,
      map_intCast])
  T_prod n a b := hφ (by
    rw [LinearMap.flip_apply, hP, hP, hΩ, prod_neg_two_vac, T_prod, map_add, hP, hP,
      LinearMap.flip_apply, LinearMap.flip_apply, hP, hP, hΩ, prod_neg_two_vac, prod_neg_two_vac])
  borcherds {p q a b} c m n k ha hb := by
    cases p with
    | odd =>
      have h0 : a = 0 := ha.symm
      subst h0
      simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_self, finiteSum_zero]
    | even =>
      cases q with
      | odd =>
        have h0 : b = 0 := hb.symm
        subst h0
        simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_self, finiteSum_zero]
      | even =>
        apply hφ
        rw [map_finiteSum_of_injective φ hφ, map_finiteSum_of_injective φ hφ]
        have h := borcherds (𝕜 := S) (p := Parity.even) (q := Parity.even) (φ c) m n k
          (VertexAlgebra.proj_even_eq (φ a)) (VertexAlgebra.proj_even_eq (φ b))
        refine Eq.trans (finiteSum_congr fun j => ?_) (h.trans (finiteSum_congr fun j => ?_))
        · rw [map_smulₛₗ, hP, hP, map_genChoose, map_intCast]
        · simp only [map_smulₛₗ, map_sub, hP, map_mul, map_pow, map_neg, map_one, map_genChoose,
            map_intCast, map_intSign, Parity.koszulSign_even_left]
  odd_eq_zero _ := rfl

theorem VertexAlgebra.ofInjective_isVertexHom (φ : U →ₛₗ[σ] V) (hφ : Function.Injective φ) (Ω : U)
    (P : ℤ → U →ₗ[R] U →ₗ[R] U) (hΩ : φ Ω = vac (𝕜 := S))
    (hP : ∀ (n : ℤ) (a b : U), φ (P n a b) = prod (𝕜 := S) n (φ a) (φ b)) :
    letI := VertexAlgebra.ofInjective φ hφ Ω P hΩ hP
    IsVertexHom φ :=
  letI := VertexAlgebra.ofInjective φ hφ Ω P hΩ hP
  ⟨hΩ, hP⟩

end Injective

section Restrict

variable (R S V : Type*) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

/-- The identity of `V`, semilinear over `algebraMap R S`. -/
def scalarMap : V →ₛₗ[algebraMap R S] V where
  toFun := id
  map_add' _ _ := rfl
  map_smul' c v := (algebraMap_smul S c v).symm

omit [Algebra ℚ R] [Algebra ℚ S] in
@[simp] theorem scalarMap_apply (v : V) : scalarMap R S V v = v := rfl

variable [VertexAlgebra S V]

/-- Restriction of scalars: a vertex algebra over `S` is one over `R`. -/
@[instance_reducible]
def VertexAlgebra.restrictScalars : VertexAlgebra R V :=
  VertexAlgebra.ofInjective (scalarMap R S V) (fun _ _ h => h) (vac (𝕜 := S))
    (fun n => LinearMap.mk₂ R (fun a b => prod (𝕜 := S) n a b)
      (fun a b c => by rw [map_add, LinearMap.add_apply])
      (fun c a b => by
        rw [← algebraMap_smul S c a, map_smul, LinearMap.smul_apply, algebraMap_smul])
      (fun a b c => by rw [map_add])
      (fun c a b => by rw [← algebraMap_smul S c b, map_smul, algebraMap_smul]))
    rfl (fun _ _ _ => rfl)

theorem scalarMap_isVertexHom :
    letI := VertexAlgebra.restrictScalars R S V
    IsVertexHom (scalarMap R S V) :=
  letI := VertexAlgebra.restrictScalars R S V
  ⟨rfl, fun _ _ _ => rfl⟩

end Restrict

section Spanning

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {U V : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U] [AddCommGroup V] [Module S V]

omit [Algebra ℚ R] [Algebra ℚ S] [VertexAlgebra R U] in
/-- Induction principle for a space spanned by the range of a map. -/
theorem span_range_induction {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤)
    {p : V → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (c : S) x, p x → p (c • x)) (hφ : ∀ u, p (φ u)) (x : V) : p x := by
  have hx : x ∈ Submodule.span S (Set.range φ) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨u, rfl⟩ := hy; exact hφ u
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul c y _ hy => exact hsmul c y hy

/-- The two sides of the Borcherds identity for bilinear products `P`. -/
def borcherdsL (P : ℤ → V →ₗ[S] V →ₗ[S] V) (a b c : V) (m n k : ℤ) (j : ℕ) : V :=
  genChoose (m : S) j • P (m + n - j) (P (k + j) a b) c

@[inherit_doc borcherdsL]
def borcherdsR (P : ℤ → V →ₗ[S] V →ₗ[S] V) (a b c : V) (m n k : ℤ) (j : ℕ) : V :=
  ((-1 : S) ^ j * genChoose (k : S) j) •
    (P (m + k - j) a (P (n + j) b c) - intSign S k • P (n + k - j) b (P (m + j) a c))

theorem borcherdsL_eventually (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hT : ∀ a b, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → P n a b = 0) (a b c : V) (m n k : ℤ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → borcherdsL P a b c m n k j = 0 := by
  obtain ⟨N, hN⟩ := hT a b
  exact ⟨((N : ℤ) - k).toNat, fun j hj => by
    rw [borcherdsL, hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]⟩

theorem borcherdsR_eventually (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hT : ∀ a b, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → P n a b = 0) (a b c : V) (m n k : ℤ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → borcherdsR P a b c m n k j = 0 := by
  obtain ⟨N, hN⟩ := hT b c
  obtain ⟨M, hM⟩ := hT a c
  exact ⟨max ((N : ℤ) - n).toNat ((M : ℤ) - m).toNat, fun j hj => by
    rw [borcherdsR, hN _ (by omega), hM _ (by omega), map_zero, map_zero, smul_zero, sub_zero,
      smul_zero]⟩

omit [Algebra ℚ S] in
theorem truncation_of_spanning {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤)
    {P : ℤ → V →ₗ[S] V →ₗ[S] V}
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) (a b : V) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → P n a b = 0 := by
  induction a using span_range_induction hs with
  | h0 => exact ⟨0, fun n _ => by rw [map_zero, LinearMap.zero_apply]⟩
  | hadd x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, fun n hn => by
      rw [map_add, LinearMap.add_apply, hN n (by omega), hM n (by omega), add_zero]⟩
  | hsmul c x hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, fun n hn => by rw [map_smul, LinearMap.smul_apply, hN n hn, smul_zero]⟩
  | hφ u =>
    induction b using span_range_induction hs with
    | h0 => exact ⟨0, fun n _ => by rw [map_zero]⟩
    | hadd x y hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, fun n hn => by rw [map_add, hN n (by omega), hM n (by omega), add_zero]⟩
    | hsmul c x hx =>
      obtain ⟨N, hN⟩ := hx
      exact ⟨N, fun n hn => by rw [map_smul, hN n hn, smul_zero]⟩
    | hφ v =>
      obtain ⟨N, hN⟩ := truncation (𝕜 := R) u v
      exact ⟨N, fun n hn => by rw [hP, hN n hn, map_zero]⟩

theorem borcherds_of_spanning {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤)
    {P : ℤ → V →ₗ[S] V →ₗ[S] V}
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) (a b c : V) (m n k : ℤ) :
    finiteSum (borcherdsL P a b c m n k) = finiteSum (borcherdsR P a b c m n k) := by
  have hT := truncation_of_spanning hs hP
  have hL := borcherdsL_eventually P hT
  have hR := borcherdsR_eventually P hT
  induction a using span_range_induction hs with
  | h0 =>
    rw [finiteSum_eq_zero fun j => ?_, finiteSum_eq_zero fun j => ?_]
    · simp [borcherdsR]
    · simp [borcherdsL]
  | hadd x y hx hy =>
    have h1 : borcherdsL P (x + y) b c m n k =
        fun j => borcherdsL P x b c m n k j + borcherdsL P y b c m n k j := by
      funext j; simp only [borcherdsL, map_add, LinearMap.add_apply, smul_add]
    have h2 : borcherdsR P (x + y) b c m n k =
        fun j => borcherdsR P x b c m n k j + borcherdsR P y b c m n k j := by
      funext j
      simp only [borcherdsR, map_add, LinearMap.add_apply]
      module
    rw [h1, h2, finiteSum_add (hL _ _ _ _ _ _) (hL _ _ _ _ _ _),
      finiteSum_add (hR _ _ _ _ _ _) (hR _ _ _ _ _ _), hx, hy]
  | hsmul r x hx =>
    have h1 : borcherdsL P (r • x) b c m n k = fun j => r • borcherdsL P x b c m n k j := by
      funext j; simp only [borcherdsL, map_smul, LinearMap.smul_apply, smul_comm r]
    have h2 : borcherdsR P (r • x) b c m n k = fun j => r • borcherdsR P x b c m n k j := by
      funext j
      simp only [borcherdsR, map_smul, LinearMap.smul_apply, smul_comm r, smul_sub]
    rw [h1, h2, finiteSum_smul r (hL _ _ _ _ _ _), finiteSum_smul r (hR _ _ _ _ _ _), hx]
  | hφ u =>
    induction b using span_range_induction hs with
    | h0 =>
      rw [finiteSum_eq_zero fun j => ?_, finiteSum_eq_zero fun j => ?_]
      · simp [borcherdsR]
      · simp [borcherdsL]
    | hadd x y hx hy =>
      have h1 : borcherdsL P (φ u) (x + y) c m n k =
          fun j => borcherdsL P (φ u) x c m n k j + borcherdsL P (φ u) y c m n k j := by
        funext j; simp only [borcherdsL, map_add, LinearMap.add_apply, smul_add]
      have h2 : borcherdsR P (φ u) (x + y) c m n k =
          fun j => borcherdsR P (φ u) x c m n k j + borcherdsR P (φ u) y c m n k j := by
        funext j
        simp only [borcherdsR, map_add, LinearMap.add_apply]
        module
      rw [h1, h2, finiteSum_add (hL _ _ _ _ _ _) (hL _ _ _ _ _ _),
        finiteSum_add (hR _ _ _ _ _ _) (hR _ _ _ _ _ _), hx, hy]
    | hsmul r x hx =>
      have h1 : borcherdsL P (φ u) (r • x) c m n k =
          fun j => r • borcherdsL P (φ u) x c m n k j := by
        funext j; simp only [borcherdsL, map_smul, LinearMap.smul_apply, smul_comm r]
      have h2 : borcherdsR P (φ u) (r • x) c m n k =
          fun j => r • borcherdsR P (φ u) x c m n k j := by
        funext j
        simp only [borcherdsR, map_smul, LinearMap.smul_apply, smul_comm r, smul_sub]
      rw [h1, h2, finiteSum_smul r (hL _ _ _ _ _ _), finiteSum_smul r (hR _ _ _ _ _ _), hx]
    | hφ v =>
      induction c using span_range_induction hs with
      | h0 =>
        rw [finiteSum_eq_zero fun j => ?_, finiteSum_eq_zero fun j => ?_]
        · simp [borcherdsR]
        · simp [borcherdsL]
      | hadd x y hx hy =>
        have h1 : borcherdsL P (φ u) (φ v) (x + y) m n k =
            fun j => borcherdsL P (φ u) (φ v) x m n k j + borcherdsL P (φ u) (φ v) y m n k j := by
          funext j; simp only [borcherdsL, map_add, smul_add]
        have h2 : borcherdsR P (φ u) (φ v) (x + y) m n k =
            fun j => borcherdsR P (φ u) (φ v) x m n k j + borcherdsR P (φ u) (φ v) y m n k j := by
          funext j
          simp only [borcherdsR, map_add]
          module
        rw [h1, h2, finiteSum_add (hL _ _ _ _ _ _) (hL _ _ _ _ _ _),
          finiteSum_add (hR _ _ _ _ _ _) (hR _ _ _ _ _ _), hx, hy]
      | hsmul r x hx =>
        have h1 : borcherdsL P (φ u) (φ v) (r • x) m n k =
            fun j => r • borcherdsL P (φ u) (φ v) x m n k j := by
          funext j; simp only [borcherdsL, map_smul, smul_comm r]
        have h2 : borcherdsR P (φ u) (φ v) (r • x) m n k =
            fun j => r • borcherdsR P (φ u) (φ v) x m n k j := by
          funext j
          simp only [borcherdsR, map_smul, smul_comm r, smul_sub]
        rw [h1, h2, finiteSum_smul r (hL _ _ _ _ _ _), finiteSum_smul r (hR _ _ _ _ _ _), hx]
      | hφ w =>
        have h := borcherds (𝕜 := R) (p := Parity.even) (q := Parity.even) w m n k
          (VertexAlgebra.proj_even_eq u) (VertexAlgebra.proj_even_eq v)
        have h' := congrArg φ h
        have eL : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → borcherdsL (prod (𝕜 := R)) u v w m n k j = 0 :=
          borcherdsL_eventually _ (truncation (𝕜 := R)) _ _ _ _ _ _
        have eR : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → borcherdsR (prod (𝕜 := R)) u v w m n k j = 0 :=
          borcherdsR_eventually _ (truncation (𝕜 := R)) _ _ _ _ _ _
        simp only [Parity.koszulSign_even_left, mul_one] at h'
        change φ (finiteSum (borcherdsL (prod (𝕜 := R)) u v w m n k)) =
          φ (finiteSum (borcherdsR (prod (𝕜 := R)) u v w m n k)) at h'
        rw [map_finiteSum_add φ eL, map_finiteSum_add φ eR] at h'
        refine Eq.trans (finiteSum_congr fun j => ?_) (h'.trans (finiteSum_congr fun j => ?_))
        · simp only [borcherdsL, map_smulₛₗ, map_genChoose, map_intCast, hP]
        · simp only [borcherdsR, map_smulₛₗ, map_sub, hP, map_mul, map_pow, map_neg, map_one,
            map_genChoose, map_intCast, map_intSign]

/-- A vertex algebra structure on `V`, extended from `U` along a semilinear map with spanning
range. -/
@[instance_reducible]
def VertexAlgebra.ofSpanning (φ : U →ₛₗ[σ] V) (hs : Submodule.span S (Set.range φ) = ⊤)
    (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) :
    VertexAlgebra S V where
  proj := evenProj S V
  proj_add a := by simp
  proj_comp p q a := by cases p <;> cases q <;> simp
  vac := φ (vac (𝕜 := R))
  proj_vac := rfl
  T := (P (-2)).flip (φ (vac (𝕜 := R)))
  proj_T p a := by cases p <;> simp
  T_vac := by rw [LinearMap.flip_apply, hP, prod_neg_two_vac, T_vac, map_zero]
  prod := P
  proj_prod n p q a b := by cases p <;> cases q <;> simp
  truncation := truncation_of_spanning hs hP
  vac_neg_one b := by
    induction b using span_range_induction hs with
    | h0 => rw [map_zero]
    | hadd x y hx hy => rw [map_add, hx, hy]
    | hsmul c x hx => rw [map_smul, hx]
    | hφ u => rw [hP, vac_neg_one]
  vac_prod_ne n b hn := by
    induction b using span_range_induction hs with
    | h0 => rw [map_zero]
    | hadd x y hx hy => rw [map_add, hx, hy, add_zero]
    | hsmul c x hx => rw [map_smul, hx, smul_zero]
    | hφ u => rw [hP, vac_prod_ne n u hn, map_zero]
  prod_vac_neg_one a := by
    induction a using span_range_induction hs with
    | h0 => rw [map_zero, LinearMap.zero_apply]
    | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
    | hsmul c x hx => rw [map_smul, LinearMap.smul_apply, hx]
    | hφ u => rw [hP, prod_vac_neg_one]
  prod_vac_nonneg n a hn := by
    induction a using span_range_induction hs with
    | h0 => rw [map_zero, LinearMap.zero_apply]
    | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | hsmul c x hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    | hφ u => rw [hP, prod_vac_nonneg n u hn, map_zero]
  prod_T_left n a b := by
    induction a using span_range_induction hs with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]
    | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_comm c]
    | hφ u =>
      induction b using span_range_induction hs with
      | h0 => simp
      | hadd x y hx hy => simp only [map_add, hx, hy, smul_add]
      | hsmul c x hx => simp only [map_smul, hx, smul_comm c]
      | hφ v =>
        rw [LinearMap.flip_apply, hP, prod_neg_two_vac, hP, hP, prod_T_left, map_smulₛₗ, map_neg,
          map_intCast]
  T_prod n a b := by
    induction a using span_range_induction hs with
    | h0 => simp
    | hadd x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]; abel
    | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_add]
    | hφ u =>
      induction b using span_range_induction hs with
      | h0 => simp
      | hadd x y hx hy => simp only [map_add, hx, hy]; abel
      | hsmul c x hx => simp only [map_smul, hx, smul_add]
      | hφ v =>
        simp only [LinearMap.flip_apply, hP, prod_neg_two_vac, T_prod, map_add]
  borcherds {p q a b} c m n k ha hb := by
    cases p with
    | odd =>
      have h0 : a = 0 := ha.symm
      subst h0
      simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_self, finiteSum_zero]
    | even =>
      simp only [Parity.koszulSign_even_left, mul_one]
      exact borcherds_of_spanning hs hP a b c m n k
  odd_eq_zero _ := rfl

theorem VertexAlgebra.ofSpanning_isVertexHom (φ : U →ₛₗ[σ] V) (hs : Submodule.span S (Set.range φ) = ⊤)
    (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) :
    letI := VertexAlgebra.ofSpanning φ hs P hP
    IsVertexHom φ :=
  letI := VertexAlgebra.ofSpanning φ hs P hP
  ⟨rfl, fun n a b => (hP n a b).symm⟩

/-- A linear map out of a spanning image is a homomorphism if it is one on the image. -/
theorem isVertexHom_of_spanning [VertexAlgebra S V] {φ : U →ₛₗ[σ] V}
    (hs : Submodule.span S (Set.range φ) = ⊤) (hφ : IsVertexHom φ) {W : Type*} [AddCommGroup W]
    [Module S W] [VertexAlgebra S W] {χ : V →ₗ[S] W}
    (hvac : χ (φ (vac (𝕜 := R))) = vac (𝕜 := S))
    (hprod : ∀ (n : ℤ) (a b : U),
      χ (φ (prod (𝕜 := R) n a b)) = prod (𝕜 := S) n (χ (φ a)) (χ (φ b))) : IsVertexHom χ := by
  refine ⟨by rw [← hφ.map_vac, hvac], fun n a b => ?_⟩
  induction a using span_range_induction hs with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hφ u =>
    induction b using span_range_induction hs with
    | h0 => simp only [map_zero]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul c x hx => simp only [map_smul, hx]
    | hφ v => rw [← hφ.map_prod, hprod]

end Spanning

/-! ### Isomorphisms -/

section Equiv

variable (R V W : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- An isomorphism of even vertex algebras. -/
structure VertexAlgEquiv extends V ≃ₗ[R] W where
  map_vac' : toFun (vac (𝕜 := R)) = vac (𝕜 := R)
  map_prod' : ∀ (n : ℤ) (a b : V),
    toFun (prod (𝕜 := R) n a b) = prod (𝕜 := R) n (toFun a) (toFun b)

namespace VertexAlgEquiv

variable {R V W}
variable {U : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U]

instance : CoeFun (VertexAlgEquiv R V W) fun _ => V → W := ⟨fun e => e.toLinearEquiv⟩

theorem isVertexHom (e : VertexAlgEquiv R V W) :
    IsVertexHom (e.toLinearEquiv : V →ₗ[R] W) := ⟨e.map_vac', e.map_prod'⟩

/-- The underlying homomorphism. -/
def hom (e : VertexAlgEquiv R V W) : VertexAlgHom R V W := e.isVertexHom.toHom

@[simp] theorem hom_apply (e : VertexAlgEquiv R V W) (a : V) : e.hom a = e a := rfl

/-- The inverse isomorphism. -/
def symm (e : VertexAlgEquiv R V W) : VertexAlgEquiv R W V where
  toLinearEquiv := e.toLinearEquiv.symm
  map_vac' := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm _) = e.toLinearEquiv _
    rw [LinearEquiv.apply_symm_apply]; exact e.map_vac'.symm)
  map_prod' n a b := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm _) =
      e.toLinearEquiv (prod (𝕜 := R) n (e.toLinearEquiv.symm a) (e.toLinearEquiv.symm b))
    rw [LinearEquiv.apply_symm_apply]
    have h := e.map_prod' n (e.toLinearEquiv.symm a) (e.toLinearEquiv.symm b)
    refine Eq.trans ?_ h.symm
    change _ = prod (𝕜 := R) n (e.toLinearEquiv (e.toLinearEquiv.symm a))
      (e.toLinearEquiv (e.toLinearEquiv.symm b))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

@[simp] theorem apply_symm_apply (e : VertexAlgEquiv R V W) (b : W) : e (e.symm b) = b :=
  e.toLinearEquiv.apply_symm_apply b

@[simp] theorem symm_apply_apply (e : VertexAlgEquiv R V W) (a : V) : e.symm (e a) = a :=
  e.toLinearEquiv.symm_apply_apply a

/-- Composition of isomorphisms. -/
def trans (e : VertexAlgEquiv R V W) (f : VertexAlgEquiv R W U) : VertexAlgEquiv R V U where
  toLinearEquiv := e.toLinearEquiv.trans f.toLinearEquiv
  map_vac' := (congrArg f.toLinearEquiv e.map_vac').trans f.map_vac'
  map_prod' n a b := (congrArg f.toLinearEquiv (e.map_prod' n a b)).trans (f.map_prod' n _ _)

/-- The values of a composition of isomorphisms. -/
theorem trans_apply (e : VertexAlgEquiv R V W) (f : VertexAlgEquiv R W U) (x : V) : e.trans f x = f (e x) := rfl

/-- Two homomorphisms that are inverse to each other give an isomorphism. -/
def ofHoms (f : VertexAlgHom R V W) (g : VertexAlgHom R W V) (hgf : ∀ a, g (f a) = a)
    (hfg : ∀ b, f (g b) = b) : VertexAlgEquiv R V W where
  toLinearEquiv := LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap (LinearMap.ext hfg)
    (LinearMap.ext hgf)
  map_vac' := f.map_vac
  map_prod' := f.map_prod

@[simp] theorem ofHoms_apply (f : VertexAlgHom R V W) (g : VertexAlgHom R W V)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) (a : V) :
    ofHoms f g hgf hfg a = f a := rfl

end VertexAlgEquiv

end Equiv

end VertexAlgebraTools
