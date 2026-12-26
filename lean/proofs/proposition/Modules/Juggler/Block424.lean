import Juggler.Descent

namespace Juggler.Block424

private theorem checked1 : oddBlock 11 3473409 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3475457 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3477505 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3479553 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3473409 ≤ i) (hi : i < 3481601) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3477505
  ·
    by_cases cut1_2 : i < 3475457
    ·
      exact oddBlockSound 11 3473409 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3475457 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3479553
    ·
      exact oddBlockSound 11 3477505 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3479553 checked4 i (by omega) (by omega)

end Juggler.Block424
