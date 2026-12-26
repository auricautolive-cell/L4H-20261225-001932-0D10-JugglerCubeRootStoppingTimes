import Juggler.Descent

namespace Juggler.Block156

private theorem checked1 : oddBlock 11 1277953 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1280001 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1282049 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1284097 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1277953 ≤ i) (hi : i < 1286145) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1282049
  ·
    by_cases cut1_2 : i < 1280001
    ·
      exact oddBlockSound 11 1277953 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1280001 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1284097
    ·
      exact oddBlockSound 11 1282049 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1284097 checked4 i (by omega) (by omega)

end Juggler.Block156
