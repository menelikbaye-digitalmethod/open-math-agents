import "server-only";
import { env } from "cloudflare:workers";
import { declarationStore, type DeclD1 } from "@/lib/countrydecl";

/** The declared countries (lib/countrydecl.ts), kept in the submissions database (the SUBMISSIONS D1 binding). */
export const countryDeclarations = declarationStore(() => {
  try { return (env as unknown as { SUBMISSIONS?: DeclD1 }).SUBMISSIONS ?? null; } catch { return null; }
});
