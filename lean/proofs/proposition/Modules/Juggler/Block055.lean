import Juggler.Descent

namespace Juggler.Block055

private theorem checked1 : oddBlock 11 450561 = true := by decide +kernel
private theorem checked2 : oddBlock 11 452609 = true := by decide +kernel
private theorem checked3 : oddBlock 11 454657 = true := by decide +kernel
private theorem checked4 : oddBlock 11 456705 = true := by decide +kernel

theorem covered (i : Nat) (lo : 450561 ≤ i) (hi : i < 458753) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 454657
  ·
    by_cases cut1_2 : i < 452609
    ·
      exact oddBlockSound 11 450561 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 452609 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 456705
    ·
      exact oddBlockSound 11 454657 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 456705 checked4 i (by omega) (by omega)

end Juggler.Block055
