import Juggler.Descent

namespace Juggler.Block455

private theorem checked1 : oddBlock 11 3727361 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3729409 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3731457 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3733505 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3727361 ≤ i) (hi : i < 3735553) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3731457
  ·
    by_cases cut1_2 : i < 3729409
    ·
      exact oddBlockSound 11 3727361 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3729409 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3733505
    ·
      exact oddBlockSound 11 3731457 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3733505 checked4 i (by omega) (by omega)

end Juggler.Block455
