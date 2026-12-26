import Juggler.Descent

namespace Juggler.Block128

private theorem checked1 : oddBlock 11 1048577 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1050625 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1052673 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1054721 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1048577 ≤ i) (hi : i < 1056769) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1052673
  ·
    by_cases cut1_2 : i < 1050625
    ·
      exact oddBlockSound 11 1048577 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1050625 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1054721
    ·
      exact oddBlockSound 11 1052673 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1054721 checked4 i (by omega) (by omega)

end Juggler.Block128
