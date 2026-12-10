import SBM.TemperedPathPolish

open MeasureTheory

namespace SBM

noncomputable instance : MeasurableSpace TemperedPathSpace := borel _

instance : BorelSpace TemperedPathSpace := ⟨rfl⟩

end SBM
