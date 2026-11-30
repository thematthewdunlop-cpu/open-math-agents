import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# Naturality of the associated sheaf

Source: https://mathoverflow.net/questions/51467
Credit: @thematthewdunlop-cpu

The question asks for an intrinsic characterization of those functors on the
value category for which the canonical comparison from sheafifying after
composition to composing after sheafification is an isomorphism. In Mathlib,
this is the Beck--Chevalley-style `PreservesSheafification` condition.
-/

namespace OMA.S_mo_51467

open CategoryTheory

universe u v u₁ v₁ u₂ v₂

theorem main :
    ∀ {C : Type u} [Category.{v, u} C] (J : GrothendieckTopology C)
      {A : Type u₁} {B : Type u₂}
      [Category.{v₁, u₁} A] [Category.{v₂, u₂} B]
      (α : A ⥤ B)
      {aC : (Cᵒᵖ ⥤ A) ⥤ Sheaf J A}
      (adjC : aC ⊣ sheafToPresheaf J A)
      {aD : (Cᵒᵖ ⥤ B) ⥤ Sheaf J B}
      (adjD : aD ⊣ sheafToPresheaf J B)
      [J.HasSheafCompose α],
      J.PreservesSheafification α ↔
        IsIso (sheafComposeNatTrans J α adjC adjD) := by
  sorry

end OMA.S_mo_51467
