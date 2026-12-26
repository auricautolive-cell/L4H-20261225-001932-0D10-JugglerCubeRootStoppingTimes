import Juggler.Descent

namespace Juggler.Block101

private theorem checked1 : oddBlock 11 827393 = true := by decide +kernel
private theorem checked2 : oddBlock 11 829441 = true := by decide +kernel
private theorem checked3 : oddBlock 11 831489 = true := by decide +kernel
private theorem checked4 : oddBlock 11 833537 = true := by decide +kernel

theorem covered (i : Nat) (lo : 827393 ≤ i) (hi : i < 835585) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 831489
  ·
    by_cases cut1_2 : i < 829441
    ·
      exact oddBlockSound 11 827393 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 829441 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 833537
    ·
      exact oddBlockSound 11 831489 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 833537 checked4 i (by omega) (by omega)

end Juggler.Block101
