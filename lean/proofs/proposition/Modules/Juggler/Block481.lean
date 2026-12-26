import Juggler.Descent

namespace Juggler.Block481

private theorem checked1 : oddBlock 11 3940353 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3942401 = true := by decide +kernel
private theorem checked3 : oddBlock 10 3944449 = true := by decide +kernel
private theorem checked4 : oddBlock 9 3945473 = true := by decide +kernel
private theorem checked5 : oddBlock 8 3945985 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3940353 ≤ i) (hi : i < 3946241) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_5 : i < 3945473
  ·
    by_cases cut1_3 : i < 3944449
    ·
      by_cases cut1_2 : i < 3942401
      ·
        exact oddBlockSound 11 3940353 checked1 i (by omega) (by omega)
      ·
        exact oddBlockSound 11 3942401 checked2 i (by omega) (by omega)
    ·
      exact oddBlockSound 10 3944449 checked3 i (by omega) (by omega)
  ·
    by_cases cut4_5 : i < 3945985
    ·
      exact oddBlockSound 9 3945473 checked4 i (by omega) (by omega)
    ·
      exact oddBlockSound 8 3945985 checked5 i (by omega) (by omega)

end Juggler.Block481
