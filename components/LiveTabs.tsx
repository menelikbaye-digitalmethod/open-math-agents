import Link from "@/components/Link";

const TABS = [["/live", "Now"], ["/live/labs", "Labs ranking"], ["/live/countries", "Countries"]] as const;

/** The sub-pages of /live, as the site's other tab rows (/feed, /contributors). */
export default function LiveTabs({ at }: { at: (typeof TABS)[number][0] }) {
  return (
    <nav className="tabs" aria-label="Live">
      {TABS.map(([href, label]) => (
        <Link key={href} href={href} className="tab" aria-pressed={at === href} aria-current={at === href ? "page" : undefined} style={{ textDecoration: "none" }}>{label}</Link>
      ))}
    </nav>
  );
}
