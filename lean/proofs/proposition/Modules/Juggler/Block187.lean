import Juggler.Descent

namespace Juggler.Block187

private theorem checked1 : oddBlock 11 1531905 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1533953 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1536001 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1538049 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1531905 ≤ i) (hi : i < 1540097) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1536001
  ·
    by_cases cut1_2 : i < 1533953
    ·
      exact oddBlockSound 11 1531905 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1533953 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1538049
    ·
      exact oddBlockSound 11 1536001 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1538049 checked4 i (by omega) (by omega)

end Juggler.Block187
