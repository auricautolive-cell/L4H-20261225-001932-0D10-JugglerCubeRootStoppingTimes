import Juggler.Descent

namespace Juggler.Block430

private theorem checked1 : oddBlock 11 3522561 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3524609 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3526657 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3528705 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3522561 ≤ i) (hi : i < 3530753) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3526657
  ·
    by_cases cut1_2 : i < 3524609
    ·
      exact oddBlockSound 11 3522561 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3524609 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3528705
    ·
      exact oddBlockSound 11 3526657 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3528705 checked4 i (by omega) (by omega)

end Juggler.Block430
