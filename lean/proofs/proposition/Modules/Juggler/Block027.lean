import Juggler.Descent

namespace Juggler.Block027

private theorem checked1 : oddBlock 11 221185 = true := by decide +kernel
private theorem checked2 : oddBlock 11 223233 = true := by decide +kernel
private theorem checked3 : oddBlock 11 225281 = true := by decide +kernel
private theorem checked4 : oddBlock 11 227329 = true := by decide +kernel

theorem covered (i : Nat) (lo : 221185 ≤ i) (hi : i < 229377) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 225281
  ·
    by_cases cut1_2 : i < 223233
    ·
      exact oddBlockSound 11 221185 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 223233 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 227329
    ·
      exact oddBlockSound 11 225281 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 227329 checked4 i (by omega) (by omega)

end Juggler.Block027
