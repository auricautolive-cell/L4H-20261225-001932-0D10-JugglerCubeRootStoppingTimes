import Juggler.Descent

namespace Juggler.Block211

private theorem checked1 : oddBlock 11 1728513 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1730561 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1732609 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1734657 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1728513 ≤ i) (hi : i < 1736705) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1732609
  ·
    by_cases cut1_2 : i < 1730561
    ·
      exact oddBlockSound 11 1728513 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1730561 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1734657
    ·
      exact oddBlockSound 11 1732609 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1734657 checked4 i (by omega) (by omega)

end Juggler.Block211
