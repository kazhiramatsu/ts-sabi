import JsxRead

namespace ECMA.JSX

theorem Corresponds.component {ts js : List Nat} {f : File} (pair : Corresponds ts js f)
    {b : Layout Attributes} (mem : b ∈ f.layouts) (x : Int) :
    (b.root.run attributes x).value = .big (b.fn.invoke x) ∧
      (b.lowered.root.run properties x).value = .big (b.fn.invoke x) := by
  obtain ⟨_,_,ok⟩ := wellScoped_member pair.checked mem
  exact Layout.exact ok x

theorem Corresponds.order {ts js : List Nat} {f : File} (pair : Corresponds ts js f) (x : Int) :
    (readTS ts).map (fun source => source.events attributes x) =
    (readJS js).map (fun target => target.events properties x) := by
  simp [pair.1, pair.2, File.order]

end ECMA.JSX
