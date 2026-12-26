import Juggler.Descent

namespace Juggler.Block267

private theorem checked1 : oddBlock 11 2187265 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2189313 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2191361 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2193409 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2187265 ≤ i) (hi : i < 2195457) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2191361
  ·
    by_cases cut1_2 : i < 2189313
    ·
      exact oddBlockSound 11 2187265 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2189313 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2193409
    ·
      exact oddBlockSound 11 2191361 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2193409 checked4 i (by omega) (by omega)

end Juggler.Block267
