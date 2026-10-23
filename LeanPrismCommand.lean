import Weir
import Lean.Server.Watchdog

def leanPrismProxyConfig : Weir.ProxyConfig where
  name := "lean-prism"
  repository := "https://codeberg.org/wvhulle/lean-prism"
  pluginTarget := "lean-prism/lean-server-plugin"
  pluginFileName := "liblean_x2dprism_LeanPrism_shared.so"
  providedCapabilities := Lean.Server.Watchdog.mkLeanServerCapabilities
  plainServeWhenIdle := true
  dependencyNames := #["LeanPrism", "lean-prism"]

def printUsage : IO UInt32 := do
  IO.eprintln "Usage: lean-prism serve [-- <arguments for the Lean server>]"
  IO.eprintln ""
  IO.eprintln "Runs the Lean language server of the current Lake project with Lean-Prism loaded,"
  IO.eprintln "built for the project's Lean version."
  return 1

def main : List String → IO UInt32
  | "serve" :: "--" :: leanServerArgs => Weir.runProxy leanPrismProxyConfig leanServerArgs.toArray
  | ["serve"] => Weir.runProxy leanPrismProxyConfig #[]
  | _ => printUsage
