import Juggler.Descent

namespace Juggler.Block236

private theorem checked1 : oddBlock 11 1933313 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1935361 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1937409 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1939457 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1933313 ≤ i) (hi : i < 1941505) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1937409
  ·
    by_cases cut1_2 : i < 1935361
    ·
      exact oddBlockSound 11 1933313 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1935361 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1939457
    ·
      exact oddBlockSound 11 1937409 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1939457 checked4 i (by omega) (by omega)

end Juggler.Block236
