import Juggler.Descent

namespace Juggler.Block102

private theorem checked1 : oddBlock 11 835585 = true := by decide +kernel
private theorem checked2 : oddBlock 11 837633 = true := by decide +kernel
private theorem checked3 : oddBlock 11 839681 = true := by decide +kernel
private theorem checked4 : oddBlock 11 841729 = true := by decide +kernel

theorem covered (i : Nat) (lo : 835585 ≤ i) (hi : i < 843777) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 839681
  ·
    by_cases cut1_2 : i < 837633
    ·
      exact oddBlockSound 11 835585 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 837633 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 841729
    ·
      exact oddBlockSound 11 839681 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 841729 checked4 i (by omega) (by omega)

end Juggler.Block102
